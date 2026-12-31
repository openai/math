module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Packet
import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Arena.Reflect
import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Arena.Collision
import OAI.NumberTheory.Langlands.Panel.PanelBookProof
import OAI.NumberTheory.Langlands.Panel.PanelSplitProof
import OAI.NumberTheory.Langlands.Panel.EvalProof
import OAI.NumberTheory.Langlands.Panel.PanelNormalize
import OAI.ArithmeticGeometry.Langlands.SparseClosure

/-! # Geometry closure -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

open ArithmeticGeometry.Langlands

attribute [local instance] Panel.bookAPI Panel.splitAPI Panel.evalAPI_of_panel

theorem clash : Clash := by
  intro p Λ Ω _ _ m w ρ hw P pkt
  let a : Arena p := {
    Λ, Ω, m, w, pkt
    r := ρ
    ready := hw
    stage := P.left
    sparse := Panel.sparse_left sparsePadding P.panel
    mirrors := fun E x => P.left.panel.models_eval E x
  }
  exact a.contradiction fun i => (a.reflection i).some

