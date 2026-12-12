module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.FaceEff
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.DisplayEff
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.SimplexOracle

/-!
# Effective face diagram for a system of equations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology


open Effective

@[effect] lemma PolyMap.eff_face : Eff (@face) := by
  unfold face baryP
  simp only [Pi.sub_apply]
  eff

@[effect] lemma FaceIdx.eff_facet : Eff (@facet) := by unfold facet; eff

@[effect] lemma FaceIdx.eff_top : Eff top := by unfold top; eff

@[effect] lemma FaceIdx.eff_short : Eff short := by unfold short; eff

@[effect] lemma FaceIdx.fin : Can (INPUT n k : ℕ, finData (FaceIdx n k)) := by
  unfold FaceIdx StrictMono
  eff

@[effect] lemma FaceIdx.fin_total : Can (INPUT n, finData (Σ k, FaceIdx n k)) := by
  eff_intro n
  eff_apply can_finData_transfer _ _ (short n).symm <;> eff

set_option synthInstance.maxSize 1000

@[effect] lemma Eqns.eff_onFace : Eff (@Eqns.onFace) := by
  unfold onFace
  eff

@[effect] lemma Leaf.eff_onFace [ESATheory] : Eff (@Leaf.onFace) := by
  unfold onFace
  eff

namespace Eqns

variable [ViewAPI] [FreeAbAPI]

@[effect] lemma cell_data :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m), cellData p.diagram.cell) := by
  eff_intro n m p
  eff_split
  · eff_apply FaceIdx.fin_total n; eff
  eff_split
  · eff_change INPUT i : Σ k, FaceIdx n k, schemeData (p.onFace i.2).space
    eff
  eff_split
  · eff_change INPUT i : Σ k, FaceIdx n k, getE (-(i.1 : ℤ))
    eff
  eff_change INPUT i j : Σ k, FaceIdx n k, getE (p.diagram.cell.d i j)
  eff_apply FaceData.eff_d _ p.diagram
  · eff_change decEqE (Σ k, FaceIdx n k)
    eff
  · eff_change INPUT (k : ℕ) (j : FaceIdx n (k+1)) (a : Fin (k+2)),
      getE (j.facet a) ∧ₑ getE (p.mapsFacet j a).arrow
    eff

end Eqns
end OAI.NumberTheory.Transcendence.Rect
