module

public meta import Lean.CoreM

/-! # Reading proof inputs relative to a Lean library

Lake can compile a module from another package's working directory. Ordinarily
we read inputs relative to the source root of the current library. For a library
of generated modules, set `proofInput.rootDir` to the relative path from that
source root to the tree containing the inputs.
-/

public meta section

namespace OAI.Tactic

open Lean System

register_option proofInput.rootDir : String := {
  defValue := "."
  descr := "Root of the proof inputs, relative to the current library source root."
}

/-- Resolve a path relative to the configured input directory.
Absolute input paths pass through unchanged. -/
def resolveProofInput (path : FilePath) : CoreM FilePath := do
  if path.isAbsolute then return path
  let file := (← IO.currentDir) / (← readThe Core.Context).fileName
  let mut root := file
  for _ in [:(← getEnv).mainModule.getNumParts] do
    let some dir := root.parent | throwError "cannot find the source root of {file}"
    root := dir
  return root / proofInput.rootDir.get (← getOptions) / path

/-- Read binary data from the configured input directory. -/
def readBinaryInput (path : FilePath) : CoreM ByteArray := do
  IO.FS.readBinFile (← resolveProofInput path)

/-- Read text from the configured input directory. -/
def readTextInput (path : FilePath) : CoreM String := do
  IO.FS.readFile (← resolveProofInput path)

end OAI.Tactic
