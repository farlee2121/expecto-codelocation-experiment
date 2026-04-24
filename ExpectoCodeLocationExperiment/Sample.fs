module Tests

open Expecto
open System.Reflection

type LetMeGetTheCurrentAssembly = private Case of unit


module AssemblyMetadata =
  open System.Reflection.Metadata
  open Mono.Reflection
  open System.Reflection.Metadata.Ecma335

  let listStringLiteralsInMethod (methodBase: #MethodBase) : string list = 
    let instructions = Mono.Reflection. Disassembler.GetInstructions(methodBase)
    
    
    let tryGetStringLiteral (instruction: Instruction) : string option =
      if instruction.OpCode.Value = (int16)ILOpCode.Ldstr 
      then Some (string instruction.Operand)
      else None

    instructions
    |> Seq.choose tryGetStringLiteral
    |> List.ofSeq
  
  type ILLocation = {
    methodToken : MethodDefinitionHandle
    instructionOffset: int
  }

  let locateStringLiteralsInMethod (methodBase: #MethodBase) : (string*ILLocation) list = 
    let instructions = Mono.Reflection. Disassembler.GetInstructions(methodBase)
    
    
    let tryGetStringLiteral (instruction: Instruction) =
      if instruction.OpCode.Value = (int16)ILOpCode.Ldstr 
      then
        let location = {
          methodToken = MetadataTokens.MethodDefinitionHandle(methodBase.MetadataToken)
          instructionOffset = instruction.Offset
        } 
        Some ((string instruction.Operand), location)
      else None

    instructions
    |> Seq.choose tryGetStringLiteral
    |> List.ofSeq
  
  let getSequencePointsForMethod (metaReader: MetadataReader) (methodInfo: #MethodBase) : SequencePoint array = 
    let debugInfoHandle = MetadataTokens.MethodDefinitionHandle(methodInfo.MetadataToken).ToDebugInformationHandle()
    let debugInfo = metaReader.GetMethodDebugInformation(debugInfoHandle)
    
    // if not debugInfo.SequencePointsBlob.IsNil then
    //   debugInfo.GetSequencePoints() |> Array.ofSeq
    // else Array.empty
    
    // TODO: This try-catch is horribly slow. Try to replace it
    try
      debugInfo.GetSequencePoints() |> Array.ofSeq
    with | :? System.BadImageFormatException -> Array.empty

  // let getSequencePointsRecursive (metaReader: MetadataReader) (methodInfo: #MethodBase) : SequencePoint array = 


  let ilLocationToSourceLocation (metaReader: MetadataReader) (ilLocation: ILLocation) = 
    // Q: is loading and iterating this over and over going to be slow? 
    // If so, then I think I should just return a dictionary of sequence points so I can look everything up by offset without hiding caching inside the method
    let debugInfoHandle = ilLocation.methodToken.ToDebugInformationHandle()
    let debugInfo = metaReader.GetMethodDebugInformation(debugInfoHandle)
    let maybeSequencePoint = debugInfo.GetSequencePoints() |> Seq.tryFind (fun sp -> sp.Offset = ilLocation.instructionOffset)
    match maybeSequencePoint with 
    | None -> None
    | Some sp -> 
      // NOTE: Mono.Cecil's Instruction type has a SequencePoint member readily available
      let document = metaReader.GetDocument(sp.Document)
      let documentName = metaReader.GetString(document.Name)
      Some {
        sourcePath = documentName
        lineNumber = sp.StartLine
      }

  open System
  let flattenNestedTypes (t: Type) : Type array=
    let rec recurse (t: Type) : Type array =
      let children = t.GetNestedTypes() |> Array.collect recurse 
      Array.concat [ [|t|]; children]
    recurse t

  let getSearchableILForType (t: Type) : MethodBase array = 
    // IMPORTANT: by default, GetMethods and GetConstructors will only get public instance methods. These binding flags get all public, private, instance, and static methods.
    //            We might be able to narrow this list (i.e. just the TypeInitializer on the constructor side). It'll take some experimenting
    let allMethodsFlags = BindingFlags.Instance ||| BindingFlags.Static ||| BindingFlags.Public ||| BindingFlags.NonPublic
    [ 
      t.GetMethods(allMethodsFlags) |> Seq.cast<MethodBase>; 
      t.GetConstructors(allMethodsFlags) |> Seq.cast<MethodBase>
    ] 
    |> Seq.concat 
    |> Array.ofSeq


  let getMethodsRecursive (methodBase: #MethodBase) : MethodBase list = 
    let rec recurse (methodBase: MethodBase) : MethodBase list =
      if methodBase.GetMethodBody() |> (not << isNull)
      then
        let instructions = Mono.Reflection.Disassembler.GetInstructions(methodBase) |> List.ofSeq
        
        let tryGetCalledMethods (instruction: Instruction) =
          match instruction.Operand with
          | :? MethodInfo as mi -> recurse mi
          | _ -> []

        let childMethods = instructions |> List.collect tryGetCalledMethods

        methodBase :: childMethods
      else []
      
    recurse methodBase

open System.Reflection.Metadata
open System.IO


module Examples = 
  let testCaseExample = testCase "hi there" (fun () -> ())

[<Tests>]
let tests =
  testList "samples" [

    testAsync "I'm async" {
      Expect.isTrue true "some content so I can tell what it is in disassembly"
    }

    testTask "I'm task" {
      Expect.isTrue true "wow. I ran a task test"
    }

    testTheory "I'm theory" [1;2;3] <| fun i -> ()

    testCase "universe exists (╭ರᴥ•́)" <| fun _ ->
      let getNameForDocumentHandle (metaReader: MetadataReader) (docHandle: DocumentHandle) =
        let document = metaReader.GetDocument(docHandle)
        metaReader.GetString(document.Name)

      let getSequencePointByDocumentLookup (metaReader: MetadataReader) (searchables: MethodBase array) =
        let allSequencePoints  = searchables |> Array.collect (AssemblyMetadata.getSequencePointsForMethod metaReader) 
        
        allSequencePoints 
        |> Array.groupBy _.Document 
        |> Array.map (fun (key, sp) -> getNameForDocumentHandle metaReader key, sp |> Array.sortBy _.Offset)
        |> Map<string, SequencePoint array>

      let getNearestSubsequentSequencePoint (metaReader: MetadataReader) (seqPointLookup: Map<string,SequencePoint array>) (ilLoc: AssemblyMetadata.ILLocation) : SequencePoint option = 
        let debugInfoHandle = ilLoc.methodToken.ToDebugInformationHandle()
        let debugInfo = metaReader.GetMethodDebugInformation(debugInfoHandle)
        let targetDocName = debugInfo.Document |> getNameForDocumentHandle metaReader

        let maxOffsetOvershoot= ilLoc.instructionOffset + 5
        seqPointLookup |> Map.tryFind targetDocName
        |> Option.bind (fun seqPoints -> 
          seqPoints |> Array.tryFind (fun p -> ilLoc.instructionOffset <= p.Offset && p.Offset < maxOffsetOvershoot && not p.IsHidden)  
        )

      let assembly = Assembly.GetAssembly(typeof<LetMeGetTheCurrentAssembly>)

      let pdbPath = Path.ChangeExtension(assembly.Location, "pdb")
      use pdbStream = new FileStream(pdbPath, FileMode.Open, FileAccess.Read, FileShare.ReadWrite)
      use metadataProvider = MetadataReaderProvider.FromPortablePdbStream(pdbStream)
      let metaReader = metadataProvider.GetMetadataReader()


      // let allTypes = assembly.GetTypes() |> Array.collect AssemblyMetadata.flattenNestedTypes
      // let allSearchables = allTypes |> Array.collect AssemblyMetadata.getSearchableILForType
      // let spLookup = getSequencePointByDocumentLookup metaReader allSearchables

      // let mapLocation (st : string, ilLoc : AssemblyMetadata.ILLocation) = 
      //     // (st, (AssemblyMetadata.ilLocationToSourceLocation metaReader ilLoc))
      //     (st, getNearestSubsequentSequencePoint metaReader spLookup ilLoc)

      let mysteriousType= assembly.GetType("<StartupCode$ExpectoCodeLocationExperiment>.$Tests")
      let allChildrenOfTypeInitializer =  AssemblyMetadata.getMethodsRecursive (mysteriousType.TypeInitializer :> MethodBase)
      // let mysMethods = mysteriousType |> AssemblyMetadata.getSearchableILForType
      let mysMethods = allChildrenOfTypeInitializer |> Array.ofList
      let mysLocations = 
        mysMethods
        |> Array.collect (AssemblyMetadata.locateStringLiteralsInMethod >> Array.ofList)

      let childSequencePoints = mysMethods |> Array.collect (AssemblyMetadata.getSequencePointsForMethod metaReader)



      let possibleLambdaType  = assembly.GetTypes() |> Array.filter (fun t -> t.Name.Contains("@"))
      let possibleLambdaMethods = possibleLambdaType |> Array.collect _.GetMethods()
      let plmLiterals = possibleLambdaMethods |> Seq.collect AssemblyMetadata.locateStringLiteralsInMethod |> Array.ofSeq
      let plnSeqPoints = possibleLambdaMethods |> Seq.collect (AssemblyMetadata.getSequencePointsForMethod metaReader) |> Array.ofSeq
      
      let spLookup = getSequencePointByDocumentLookup metaReader (possibleLambdaMethods |> Seq.cast<MethodBase> |> Array.ofSeq)
      let mapLocation (st : string, ilLoc : AssemblyMetadata.ILLocation) = 
        // (st, (AssemblyMetadata.ilLocationToSourceLocation metaReader ilLoc))
        (st, getNearestSubsequentSequencePoint metaReader spLookup ilLoc)

      let mysSourceLocations =
        mysLocations
        |> Array.map mapLocation

      let testInTestList = mysLocations.[3]
      let maybeLocate = testInTestList |> mapLocation
      ()

    testCaseAsync "when true is not (should fail)" <| async {
      let projectPath = Path.Combine(__SOURCE_DIRECTORY__, "ExpectoCodeLocationExperiment.fsproj")
      let! tests = Expecto.CodeLocation.ASTCodeLocation.getExpectoTestFromProjectByFile projectPath
      let subject = false
      Expect.isTrue subject "I should fail because the subject is false"
    }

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

    let flatTests = Expecto.Test.toTestCodeList tests

    let asyncTest = flatTests |> List.find (fun t -> t.name |> List.last = "I'm async")
    
    ()
]