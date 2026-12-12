module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Face
public import OAI.NumberTheory.Transcendence.Eff.Finsets
public import OAI.NumberTheory.Transcendence.MumfordTate.A.FreeAbAPI
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiDefs
public import OAI.NumberTheory.Transcendence.Eff.Arithmetic

/-!
# Effectiveness for the face diagram constructions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FaceData

open Set Filter Topology


open Effective CategoryTheory Simplicial Betti

variable {C : Type*} [Category.{0} C]

abbrev arr (D : FaceData C) {k} (j : D.I (k+1)) (a : Fin (k+2)) :
    D.cell.X ⟨_, D.face j a⟩ ⟶ D.cell.X ⟨_, j⟩ :=
  D.δ j a

lemma eff_d [FreeAbAPI] :
    Can (ALL (C : Type*) [Category.{0} C] (D : FaceData C)
      [∀ k, ERep (D.I k)] [∀ i j, ERep (D.cell.X i ⟶ D.cell.X j)],
      decEqE D.Idx ⟶ₑ
      (INPUT (k : ℕ) (j : D.I (k+1)) (a : Fin (k+2)), getE (D.face j a) ∧ₑ getE (D.arr j a)) ⟶ₑ
      (INPUT i j : D.Idx, getE (D.cell.d i j))) := by
  eff_intro C _ D _ _ _ H i j
  eff_destruct! j with [k j]
  eff_destruct! k with [] [k]
  · rw [cell_d, d_zero]
    eff
  · let u : Fin (k+2) → (D.cell.X i ⟶ℤ D.cell.X ⟨_, j⟩) :=
      fun a => D.spot i (D.face j a) (D.δ j a)
    eff_change getE (altSum u)
    eff_have : getE u
    · unfold u
      eff_intro a
      eff_have := H k j a
      iterate 3 eff
      eff_cases h : i = ⟨_, D.face j a⟩
      · eff
      · subst i
        simp [spot]
        eff_change getE (FreeAbelianGroup.of (D.arr j a))
        eff
      · rw [D.spot_of_ne h]
        eff
    unfold altSum
    eff

@[effect] lemma eff_weight : Eff weight := by unfold weight; eff

open Opposite

namespace Section

abbrev gen {D : FaceData C} {F : C ⥤ SSet.{0}} (s : D.Section F) (i : D.cell.ι) :
    SS.Gen (F.obj (D.cell.X i)) i.1 :=
  s.atSimplex i.2

lemma eff_evalH :
    Can (ALL (C : Type*) [Category.{0} C] (D : FaceData C) (F : C ⥤ SSet.{0})
      [ERep D.cell.ι] [∀ i q, ERep (SS.Gen (F.obj (D.cell.X i)) q)] (s : D.Section F)
      (A : Type) [AddCommGroup A] [ERep A],
      finData D.cell.ι ⟶ₑ getE (fun i : D.cell.ι => i.1) ⟶ₑ getE s.gen ⟶ₑ
      addGroupOps A ⟶ₑ INPUT x, getE (s.evalH x : A)) := by
  eff_intro C _ D F _ _ s A _ _ _ _ _ _ (x, hx)
  eff_obtain y hy (H) := hx
  rw [← hy.2, s.evalH_cl hy.1]
  let u (i : D.cell.ι) (q : ℤ) : SS.Gen (F.obj (D.cell.X i)) q → A := y.val i q
  eff_change getE u at H
  eff_change getE (∑ i : D.cell.ι, weight i.1 • u i _ (s.gen i))
  eff

end Section
end OAI.NumberTheory.Transcendence.FaceData
