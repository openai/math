module

public import Mathlib.Data.Pi.Interval
public import OAI.NumberTheory.Langlands.LatticeModifications.Fog
public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Icicle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.IncomeFunds

/-!
# Width receipts via funded closure
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cryos

open Wall Wall.WTProgram Emission Supply AG AG.Space Lab
set_option autoImplicit false

variable {I : Type} (U : UFrame I) [Serre.Available.{0}] (S : Theme I)
  {K : Ac.{0}} [Tensor K] {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {R : Roster} {X : Wall.Shape R} [ChowBM R.k] [Biv (Space R.k)]
  [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
  [ChowPointAPI R.k] [ProperCancel (Space R.k)] [WTProgram R]
  {A : Ordnance X} {F : Face} {d : Dial X F}
  {i : R.I} {n : ℕ}

/-- Uniform budget number over width appointments. -/
lemma harvest [CurtainLaw N] (c : Seal.Mode) (j : TFun N K)
    (st : ∀ e, e ≤ (X.profile i).dim → State A d i n e)
    (ib : ∀ e, e ≤ (X.profile i).dim → InjectBound A d i n e)
    {y} (hy : F.cone.Pos y)
    (C : Canvas A.D)
    (α : ((X.profile i).Aux → ℕ) → MarkCH C.rep (X.profile i).word)
    (T : Tariff) :
    ∃ r : ℝ, 0 < r ∧
      ∀ (x : Years K S) m (p : (A.alcove d).Bounty (x.venue U c F m)),
        p.Pays T → (x.venue U c F m).Staffed →
        (∀ (h : x.Hum j) u v, (A.alcove d).shelf.Domain u v →
          p.wage u v ∈ (h.rail U c F m).ribbon) →
        Icicle U x j c F m
          (∑ e ∈ Finset.Iic (X.profile i).dim, p.wide i n e C (α e)) n y r := by
  choose! k nn bounds using fun e he ↦ (ib e he).bound_wide C (α e) T
  let D := Finset.Iic (X.profile i).dim
  have knn : 0 ≤ ∑ e ∈ D, k e :=
    Finset.sum_nonneg fun e he ↦ nn e (Finset.mem_Iic.mp he)
  obtain ⟨a, ha, low⟩ : ∃ a : ℝ, 0 < a ∧ ∀ u, a ≤ y u := by
    cases isEmpty_or_nonempty F
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨u, h⟩ := Finite.exists_min y
      exact ⟨_, hy u, h⟩
  refine ⟨(1 + ∑ e ∈ D, k e) / a ^ n, by positivity, fun x m p hp v earn ↦ ⟨?_, ?_, ?_⟩⟩
  · intro _ _ _ h
    simp only [Finset.sum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e he ↦ (ib e (Finset.mem_Iic.mp he)).charge
      (st e (Finset.mem_Iic.mp he)) hp v C _ h
  · intro h _ pat
    exact Submodule.sum_mem _ fun e he ↦ hp.wideFog v
      (CurtainLaw.closed v ((h.rail U c F m).festive pat))
      (fun _ _ g ↦ earn h _ _ g pat) (st e (Finset.mem_Iic.mp he)) (ib e (Finset.mem_Iic.mp he)) C _
  · intro t ht Z
    rw [Finset.sum_apply, ← map_smul, div_div, ← mul_pow, div_mul_eq_mul_div]
    have q := hp.affords Z v (hy.smul ht).nn
    rw [add_mul, add_div]
    refine le_trans ?_ (le_add_of_nonneg_left (div_nonneg (mul_nonneg one_pos.le q.nonneg)
      (by positivity)))
    rw [Finset.sum_mul, Finset.sum_div]
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun e he ↦
      bounds e (Finset.mem_Iic.mp he) (hp.trusted Z v) q (by positivity)
        (fun u ↦ by simpa [mul_comm] using mul_le_mul_of_nonneg_left (low u) ht.le))

end OAI.NumberTheory.Langlands.LatticeModifications.Cryos
