module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite.Grades
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive

/-!
# From Pin to all complex tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite

open scoped ENNReal
open Slide

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L]
variable (K : Kite M ι L) {n : ℕ}

variable {K} [CutOK L]

private lemma by_squares (P : M.Sq ι → Prop)
    (sq : ∀ x, P (M.square x))
    (add : ∀ X Y, P X → P Y → P (X + Y))
    {X} (hx : M.PSD X) : P X := by
  obtain ⟨x, hx⟩ := hx.sum_squares
  subst X
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using sq 0
  | @insert _ _ h ih =>
    rw [Finset.sum_insert h]
    exact add _ _ (sq _) ih

variable (l : K.Laws)
include l

lemma Laws.finite {A} (ha : K.Bounded A) {X} (hx : M.PSD X) :
    FiniteFuel K.reg (K.d X) := by
  refine by_squares (fun X => FiniteFuel K.reg (K.d X)) (fun x => ?_) ?_ hx
  · exact (l.hon x).finiteFuel (energy_of_support _ (ha.pos x) (ha.neg x))
  · intro X Y fX fY
    rw [show K.d (X + Y) = (fun x => K.d X x + K.d Y x) from funext fun _ => map_add ..]
    exact fX.add fY

/-- Every horizontal realization supplies the on-grade Pin estimate. -/
def Pinned (K : Kite M ι L) : Prop := ∀ x, (K.room x).Valid

variable (hp : K.Pinned) {Y : M.Sq ι}
include hp

open scoped ModeAlg.BlockNorm
open Filter Topology

/-- Bound all deficits and propagate finiteness to every PSD test.
The constant may depend on the tests but not the grading. -/
lemma Laws.propagate (hy : M.PD Y) {X} (hx : M.PSD X) :
    ∃ C : ℝ, ∀ {n} (G : FlagChain L n), K.regular G → K.variance G Y ≠ ∞ →
      (∀ i, FiniteFuel (K.rc G i) (K.cell G X i)) ∧
      K.deficit G Y X ≤ C * (K.variance G Y).toReal := by
  let P := fun X => ∃ C : ℝ, ∀ {n} (G : FlagChain L n), K.regular G → K.variance G Y ≠ ∞ →
      (∀ i, FiniteFuel (K.rc G i) (K.cell G X i)) ∧
      K.deficit G Y X ≤ C * (K.variance G Y).toReal
  apply by_squares P _ _ hx
  swap
  · intro X Z hX hZ
    obtain ⟨c, hc⟩ := hX
    obtain ⟨d', hd⟩ := hZ
    refine ⟨c + d', fun G hg hf => ?_⟩
    rw [l.deficit_add, add_mul]
    refine ⟨fun i => ?_, add_le_add (hc G hg hf).2 (hd G hg hf).2⟩
    convert (hc G hg hf).1 i |>.add ((hd G hg hf).1 i) using 1
    ext U; simp [cell, d]; ring
  · intro x
    -- affordable after scaling down
    have afford : ∀ᶠ t in 𝓝 (0:ℝ), M.PD (Y - M.square (t • x)) := by
      have tend : Tendsto (fun t : ℝ => Y - t ^ 2 • M.square x) (𝓝 0) (𝓝 Y) := by
        have : Continuous (fun t : ℝ => Y - t ^ 2 • M.square x) := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [tend.eventually hy.near] with t ht
      rw [M.square_smul]
      exact ht (hy.hermitian.sub ((M.hermitian_square x).smul (by rfl)))
    obtain ⟨t, hpos, ht⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)).and
      (mem_nhdsWithin_of_mem_nhds afford)).exists
    change 0 < t at hpos
    let z := t • x
    refine ⟨M.a ^ 2 / (2 * M.a * t ^ 2), fun G hg hf => ?_⟩
    have hw : K.Weak G Y z := (hp z).weak G Y hy ht hg hf
    obtain ⟨hv, hw⟩ := weak_iff.mp hw
    constructor
    · intro i
      have h := (hg.piece (l.hon z) i).finiteFuel ((l.hvar_finite hg z).mp hv i)
      rw [show M.square z = t ^ 2 • M.square x from M.square_smul ..] at h
      have hinv : 0 ≤ (t ^ 2)⁻¹ := by positivity
      convert h.mul hinv using 1
      ext U
      simp [cell, d, mul_sub, hpos.ne']
    · have h := ENNReal.toReal_nonneg.trans hw
      rw [sub_nonneg, l.deficit_sym, show M.square z = t ^ 2 • M.square x from M.square_smul ..,
        l.deficit_smul, ← mul_assoc] at h
      rw [div_mul_eq_mul_div, le_div_iff₀' (by have := M.a_pos; positivity)]
      exact h

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite
