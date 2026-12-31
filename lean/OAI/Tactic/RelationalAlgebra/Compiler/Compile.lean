module
public meta import OAI.Tactic.ProofInput
public import OAI.Tactic.RelationalAlgebra.Compiler.Columns
public import OAI.Tactic.RelationalAlgebra.Compiler.Scalar
public import OAI.Tactic.RelationalAlgebra.Step.Transpose
public meta import Lean.Elab.Command

/-!
# Checking a section of a relational certificate

For example, `ra_section N "path" backend 2` reads `path/backend/2` and
adds the declarations from that section to the namespace `N`. Import the
modules for any sections it refers to first.

Each instruction applies a proved relational rule. The scalar stage proves
the side conditions declared with `ra_schema`.
-/

public meta section
namespace OAI.Tactic.RelationalAlgebra.Compiler
open Lean Elab Command

private def version := "RA2:".toUTF8

/-- Check the section and make its definitions and theorems public in the given namespace. -/
elab "ra_section " ns:ident dir:str stage:ident i:num : command => liftCoreM do
  let label := stage.getId.eraseMacroScopes.toString
  let action ← match label with
    | "payload" => pure compilePayload
    | "catalog" => pure compileCatalog
    | "backend" => pure compileBackend
    | "columns" => pure ColumnProof.run
    | "scalar" => pure Scalar.run
    | _ => throwErrorAt stage "unknown relational certificate stage {label}"
  let path := System.FilePath.mk dir.getString / label / toString i.getNat
  let bytes ← readBinaryInput path
  unless bytes.extract 0 version.size == version do
    throwError "expected header 'RA2:' in {path}"
  let aux := Name.str ((← getEnv).mainModule ++ `Aux) label
  let (_, s) ← withExporting <| withDeclNameForAuxNaming (.num aux i.getNat) <|
    action ns.getId.eraseMacroScopes { bytes, pos := version.size }
  unless s.pos == bytes.size do
    throwError "read {s.pos} bytes of {bytes.size} in {path}"

end OAI.Tactic.RelationalAlgebra.Compiler
