module Tests

open Expecto
open System.Reflection

type LetMeGetTheCurrentAssembly = private Case of unit

module TestDiscovery =  
  open System
  let matchFocusAttributes = function
    | "Expecto.FTestsAttribute" -> Some (1, Focused)
    | "Expecto.TestsAttribute" -> Some (2, Normal)
    | "Expecto.PTestsAttribute" -> Some (3, Pending)
    | _ -> None

  let allTestAttributes =
    Set [
      typeof<FTestsAttribute>.FullName
      typeof<TestsAttribute>.FullName
      typeof<PTestsAttribute>.FullName
    ]

  type MemberInfo with
    member m.HasAttributePred (pred: Type -> bool) =
      m.GetCustomAttributes true
      |> Seq.filter (fun a -> pred(a.GetType()))
      |> Seq.length |> (<) 0

    member m.HasAttributeType (attr: Type) =
      m.HasAttributePred ((=) attr)

    member m.HasAttribute (attr: string) =
      m.HasAttributePred (fun (t: Type) -> t.FullName = attr)

    member m.GetAttributes (attr: string) : Attribute seq =
      m.GetCustomAttributes true
      |> Seq.filter (fun a -> a.GetType().FullName = attr)
      |> Seq.cast

    member m.MatchTestsAttributes () =
      m.GetCustomAttributes true
      |> Seq.map (fun t -> t.GetType().FullName)
      |> Set.ofSeq
      |> Set.intersect allTestAttributes
      |> Set.toList
      |> List.choose matchFocusAttributes
      |> List.sortBy fst
      |> List.map snd
      |> List.tryHead


  let testFromMember (mi: MemberInfo) : Test option =
    let inline unboxTest v =
      if isNull v then
        "Test is null. Assembly may not be initialized. Consider adding an [<EntryPoint>] or making it a library/classlib."
        |> NullTestDiscoveryException |> raise
      else unbox v
    let getTestFromMemberInfo focusedState =
      match box mi with
      | :? FieldInfo as m when m.FieldType = typeof<Test> ->
        Some(focusedState, m.GetValue(null) |> unboxTest)
      | :? MethodInfo as m when m.ReturnType = typeof<Test> ->
        Some(focusedState, m.Invoke(null, null) |> unboxTest)
      | :? PropertyInfo as m when m.PropertyType = typeof<Test> ->
        Some(focusedState, m.GetValue(null, null) |> unboxTest)
      | _ -> None
    mi.MatchTestsAttributes ()
    |> Option.bind getTestFromMemberInfo
    |> Option.map ((<||) Test.translateFocusState)

  let listToTestListOption =
    function
    | [] -> None
    | x -> Some (TestList (x, Normal))

  let testFromType =
    let inline asMembers x = unbox<MemberInfo[]> x
    let bindingFlags = BindingFlags.Public ||| BindingFlags.Static
    fun (t: Type) ->
      [ t.GetMethods bindingFlags |> asMembers
        t.GetProperties bindingFlags |> asMembers
        t.GetFields bindingFlags |> asMembers ]
      |> Seq.collect id
      |> Seq.choose testFromMember
      |> Seq.toList
      |> listToTestListOption

  /// Scan filtered tests marked with TestsAttribute from an assembly
  let testFromAssemblyWithFilter typeFilter (a: Assembly) : Test option=
    a.GetExportedTypes()
    |> Seq.filter typeFilter
    |> Seq.choose testFromType
    |> Seq.toList
    |> listToTestListOption

  /// Scan tests marked with TestsAttribute from an assembly
  let testFromAssembly = testFromAssemblyWithFilter (fun _ -> true)
  // TODO v10 eta expansion: let testFromAssembly asm = testFromAssemblyWithFilter (fun _ -> true) asm

  /// Scan tests marked with TestsAttribute from entry assembly
  let testFromThisAssembly () = testFromAssembly (Assembly.GetEntryAssembly())

module CodeLocation =
  open System
  open Mono.Cecil
  // If the test function we've found doesn't seem to be in the test assembly, it's
  // possible we're looking at an FsCheck 'testProperty' style check. In that case,
  // the function of interest (i.e., the one in the test assembly, and for which we
  // might be able to find corresponding source code) is referred to in a field
  // of the function object.
  let isFsharpFuncType t =
    let baseType =
      let rec findBase (t:Type) =
        if t.GetTypeInfo().BaseType |> isNull || t.GetTypeInfo().BaseType = typeof<obj> then
          t
        else
          findBase (t.GetTypeInfo().BaseType)
      findBase t
    baseType.GetTypeInfo().IsGenericType && baseType.GetTypeInfo().GetGenericTypeDefinition() = typedefof<FSharpFunc<unit, unit>>

  let getFuncTypeToUse (testFunc:unit->unit) (asm:Assembly) =
    let t = testFunc.GetType()
    if t.GetTypeInfo().Assembly.FullName = asm.FullName then
      t
    else
      let nestedFunc =
        t.GetTypeInfo().GetFields()
        |> Array.tryFind (fun f -> isFsharpFuncType f.FieldType)
      match nestedFunc with
      | Some f -> f.GetValue(testFunc).GetType()
      | None -> t

  let getMethodName asm testCode =
    match testCode with
    | Sync test ->  
      let t = getFuncTypeToUse test asm
      let m = t.GetTypeInfo().GetMethods () |> Array.find (fun m -> (m.Name = "Invoke") && (m.DeclaringType = t))
      (t.FullName, m.Name)
    | SyncWithCancel _ ->
      ("Unknown SyncWithCancel", "Unknown SyncWithCancel")
    | Async _ | AsyncFsCheck _ ->
      ("Unknown Async", "Unknown Async")

  // Load the list of types in the test assembly and cache the data
  // Ref https://github.com/haf/expecto/issues/517 for comments on the performance
  let private moduleDefinitionCache = System.Collections.Concurrent.ConcurrentDictionary<string, Map<string, TypeDefinition>>()

  let private getTypesForAssembly (asm: Assembly) =

    moduleDefinitionCache.GetOrAdd(asm.Location, valueFactory = (fun loc ->
      let readerParams = ReaderParameters( ReadSymbols = true )
      let moduleDefinition = ModuleDefinition.ReadModule(loc, readerParams)

      seq { for t in moduleDefinition.GetTypes() -> (t.FullName, t) }
      |> Map.ofSeq
    ))

  // Ported from
  // https://github.com/adamchester/expecto-adapter/blob/885fc9fff0/src/Expecto.VisualStudio.TestAdapter/SourceLocation.fs
  let getSourceLocation (asm: Assembly) className methodName =
    let lineNumberIndicatingHiddenLine = 0xfeefee
    let getEcma335TypeName (clrTypeName:string) = clrTypeName.Replace("+", "/")

    let types = getTypesForAssembly asm

    let getMethods typeName =
      match types.TryFind (getEcma335TypeName typeName) with
      | Some t -> Some (t.Methods)
      | _ -> None

    let getFirstOrDefaultSequencePoint (m:MethodDefinition) =
      m.Body.Instructions
      |> Seq.tryPick (fun i ->
        let sp = m.DebugInformation.GetSequencePoint i
        if isNull sp |> not && sp.StartLine <> lineNumberIndicatingHiddenLine then
          Some sp else None)

    match getMethods className with
    | None -> SourceLocation.empty
    | Some methods ->
      let candidateSequencePoints =
        methods
        |> Seq.where (fun m -> m.Name = methodName)
        |> Seq.choose getFirstOrDefaultSequencePoint
        |> Seq.sortBy (fun sp -> sp.StartLine)
        |> Seq.toList
      match candidateSequencePoints with
      | [] -> SourceLocation.empty
      | xs -> {sourcePath = xs.Head.Document.Url ; lineNumber = xs.Head.StartLine}


  let getSourceLocationMI (asm: Assembly) (method: MethodInfo) =
    let lineNumberIndicatingHiddenLine = 0xfeefee
    let getEcma335TypeName (clrTypeName:string) = clrTypeName.Replace("+", "/")

    let types = getTypesForAssembly asm

    let getMethods typeName =
      match types.TryFind (getEcma335TypeName typeName) with
      | Some t -> Some (t.Methods)
      | _ -> None

    let getFirstOrDefaultSequencePoint (m:MethodDefinition) =
      m.Body.Instructions
      |> Seq.tryPick (fun i ->
        let sp = m.DebugInformation.GetSequencePoint i
        if isNull sp |> not && sp.StartLine <> lineNumberIndicatingHiddenLine then
          Some sp else None)


    match getMethods (method.DeclaringType.Name) with
    | None -> SourceLocation.empty
    | Some methods ->
      let candidateSequencePoints =
        methods
        |> Seq.where (fun m -> m.Name = method.Name)
        |> Seq.choose getFirstOrDefaultSequencePoint
        |> Seq.sortBy (fun sp -> sp.StartLine)
        |> Seq.toList
      match candidateSequencePoints with
      | [] -> SourceLocation.empty
      | xs -> {sourcePath = xs.Head.Document.Url ; lineNumber = xs.Head.StartLine}


  //val apply : f:(TestCode * FocusState * SourceLocation -> TestCode * FocusState * SourceLocation) -> _arg1:Test -> Test
  let getLocation (asm:Assembly) code =
    let typeName, methodName = getMethodName asm code
    try
      getSourceLocation asm typeName methodName
    with :? IO.FileNotFoundException ->
      SourceLocation.empty


  let findReferencesToMethod (method: MethodInfo) =
    ()    


module AssemblyMetadata =
  open System.Reflection
  open System.Reflection.Metadata
  open System.Reflection.Metadata.Ecma335
  open Mono.Reflection
  open System
  open System.Linq
  let getUserStrings (metadata: MetadataReader) : string list  = 
        let userStrings = ResizeArray()
        
        let nilHandle = MetadataTokens.UserStringHandle(0)
        let mutable handle : UserStringHandle = metadata.GetNextHandle(nilHandle)
        while (not handle.IsNil) do
          userStrings.Add(metadata.GetUserString(handle))
          handle <- metadata.GetNextHandle(handle)

        userStrings |> Seq.toList

  // SOURCE: https://stackoverflow.com/questions/5490025/c-sharp-reflection-and-finding-all-references 
  let findMethodReferences (methodBase: MethodBase) = 
    // MethodBase methodBase = typeof(TestClass).GetMethod("Test");
    let instructions = Mono.Reflection. Disassembler.GetInstructions(methodBase)
    
    for instruction in instructions do
        let methodInfo : MethodInfo = instruction.Operand :?> MethodInfo;

        if(methodInfo |> (not << isNull)) then
            let type' : Type = methodInfo.DeclaringType;
            let parameters : ParameterInfo[] = methodInfo.GetParameters();

            Console.WriteLine("{0}.{1}({2});",
                type'.FullName,
                methodInfo.Name,
                String.Join(", ", parameters.Select(fun p -> p.ParameterType.FullName + " " + p.Name).ToArray())
            )

  let listStringLiteralsInMethod (methodBase: #MethodBase) = 
    let instructions = Mono.Reflection. Disassembler.GetInstructions(methodBase)
    
    
    let tryGetStringLiteral (instruction: Instruction) : string option =
      if instruction.OpCode.Value = (int16)ILOpCode.Ldstr 
      then Some (string instruction.Operand)
      else None

    instructions
    |> Seq.choose tryGetStringLiteral
    |> List.ofSeq
  
  let findStringLiteralReferences (methodInfo: byte array) =
    ()

open System.Linq
open Mono.Cecil
open System.Reflection.Metadata
open System.Reflection.Metadata.Ecma335
open System.IO


module Examples = 
  let testCaseExample = testCase "hi there" (fun () -> ())

[<Tests>]
let tests =
  testList "samples" [
    testCase "universe exists (╭ರᴥ•́)" <| fun _ ->
      let assembly = Assembly.GetAssembly(typeof<LetMeGetTheCurrentAssembly>)
      let types = assembly.DefinedTypes.ToList()
      
      let methods = Examples.testCaseExample.GetType().GetMethods()
      let m = methods.First()

      let testType = typeof<Expecto.Test>
      let newTestLabel = testType.GetMethod("NewTestLabel")
      let moduleDef= ModuleDefinition.ReadModule(assembly.Location)
      let expectoModulePath= Path.Combine(Path.GetDirectoryName(assembly.Location), "Expecto.dll")
      let expectoModuleDef = ModuleDefinition.ReadModule(expectoModulePath)
      let testTypeDef = expectoModuleDef.Types.First(fun t -> t.FullName = "Expecto.Test")
      let newTestLabelDef = testTypeDef.Methods.First(fun m -> m.Name = "NewTestLabel")
      // let newTestLabelLocation = CodeLocation.getSourceLocationMI assembly newTestLabel

      let testLabelType = Expecto.Test.TestLabel.GetType()

      let invokeLocation = CodeLocation.getSourceLocationMI assembly (testLabelType.GetMethods().First())

      let case = Test.TestLabel("hi", Test.TestCase(TestCode.Sync(fun () -> ()), FocusState.Normal), FocusState.Normal)
      let instanceType = case.GetType()

      let pdbPath = Path.ChangeExtension(assembly.Location, "pdb")
      use pdbStream = new FileStream(pdbPath, FileMode.Open, FileAccess.Read, FileShare.ReadWrite)
      use metadataProvider = MetadataReaderProvider.FromPortablePdbStream(pdbStream)
      let metaReader = metadataProvider.GetMetadataReader()

      let ilStream =  m.GetMethodBody().GetILAsByteArray()
      

      let addUserStrings = AssemblyMetadata.getUserStrings metaReader

      let allStringLiterals = assembly.GetTypes() |> Array.collect _.GetMethods() |> Array.collect (AssemblyMetadata.listStringLiteralsInMethod >> Array.ofList)
      ()

    testCase "when true is not (should fail)" <| fun _ ->
      let subject = false
      Expect.isTrue subject "I should fail because the subject is false"

    testCase "I'm skipped (should skip)" <| fun _ ->
      Tests.skiptest "Yup, waiting for a sunny day..."

    testCase "I'm always fail (should fail)" <| fun _ ->
      Tests.failtest "This was expected..."

    testCase "contains things" <| fun _ ->
      Expect.containsAll [| 2; 3; 4 |] [| 2; 4 |]
                         "This is the case; {2,3,4} contains {2,4}"

    testCase "contains things (should fail)" <| fun _ ->
      Expect.containsAll [| 2; 3; 4 |] [| 2; 4; 1 |]
                         "Expecting we have one (1) in there"

    testCase "Sometimes I want to ༼ノಠل͟ಠ༽ノ ︵ ┻━┻" <| fun _ ->
      Expect.equal "abcdëf" "abcdef" "These should equal"

    test "I am (should fail)" {
      "╰〳 ಠ 益 ಠೃ 〵╯" |> Expect.equal true false
    }
  ]


[<Tests>]
let testsAboutTests = testList "Tests about Tests" [
  testCase "Instance Declaration inspection" <| fun () ->
    let getTestsFromList (test: Test) =
      match test with
      | TestLabel (_, TestList (tests, _), _) -> 
        tests
      | _ -> failwith "Not a test list"

    let testListType = tests.GetType()
    let childTests = tests |> getTestsFromList
    let testCaseType = childTests.Head.GetType()
    ()
]