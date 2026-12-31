module

public import OAI.NumberTheory.Langlands.Price.Factor.FactorBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.DG.DiagZero
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-! # Actions on tester representations scale prices -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Studio.Valid

open DG _root_.CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {L : Lab ι} {U : Studio ι} {b : ℕ}
  [CanvasLaw] (v : U.Valid L b)
  {M : Metal} {z} {r : ℝ} {k : U.test.Feasible M.C}

set_option quotPrecheck false in
local notation "Q" => (U.test.venue M.price k).P.price z

include v

lemma diag_show (g : M.Good)
    (hz : z ∈ L.tube) {F : M.C ⟶ M.C} (h : F.Shows M.price M.price r) :
    (F.diag U.test.T.bar).Shows Q Q r := by
  obtain ⟨σ,i,d,s,P,c,t⟩ := v.plank
  obtain ⟨w,hw,rfl⟩ := c hz
  have u := P.shines M v.rich (h := k) v.inside hw hz
  apply DMap.shows_of_trans (u.shows g)
  have e : _ ≫ P.light M = Light.post (P.light M) F :=
    F.diag_pull P.arm.barMap
  rw [e,mul_comm]
  exact (u.post hw g h).shows g

lemma post_factor (g : M.Good)
    (hz : z ∈ L.tube) {f : Enh M.C M.C} (h : M.price.Factor M.price f.ob r) :
    Price.Factor Q Q (f.post U.test.T.bar).ob r := by
  rcases h.nonneg.eq_or_lt with rfl|l
  · refine Price.Factor.zero.mpr fun x => ?_
    rw [DGCat.Obj.post_ob]
    exact Diag.isZero_of_ob (fun _ => Price.Factor.zero.mp h _)
  · apply Price.Factor.of_mk
    rw [← DMap.diag_mk]
    exact v.diag_show g hz (h.mk_shows l)

end OAI.NumberTheory.Langlands.LatticeModifications.Studio.Valid
