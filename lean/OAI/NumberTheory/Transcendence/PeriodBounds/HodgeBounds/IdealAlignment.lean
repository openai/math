module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Pages
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.MarkedShear
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LoopTrails
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.MatrixGates

/-!
# CollarComparison up the ideal permutation

*Arithmetic estimates* H/K. `Made`/`Ready` for a sweep and its inverse. See MarkedShear.
For the Trail from column shear hits, see DoubleLoopEstimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Matrix Equiv

lemma ccontra_tip {J R W : Type} [Fintype J] [DecidableEq J]
    [CommRing R] [AddCommGroup W] [Module R W] (g : GL J R) (x : J × Bool → W) :
    DigitWindows.ccontra W g x = tip false (g⁻¹).val x := by
  rw [DigitWindows.ccontra_eq]
  funext ⟨_,_⟩
  exact DigitWindows.mv_dbl ..

namespace ArithmeticLayout

variable {ι : Type} {I : ι → Type}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

variable (I) in
def trillBound (D : ℕ) := max D (bassBound I D)

/-- Bounded full-rank column family. -/
def IdealAlignment (M : Blocks I ℤ) (D : ℕ) : Prop :=
  (∀ i, (M i).det ≠ 0) ∧ ∀ i j k, (M i j k).natAbs ≤ D

variable {M : Blocks I ℤ} {D : ℕ}

omit [Fintype ι] [DecidableEq ι] in
lemma IdealAlignment.mono {D' : ℕ} (h : IdealAlignment M D) (h' : D ≤ D') : IdealAlignment M D' :=
  ⟨h.1, fun i j k => (h.2 i j k).trans h'⟩

lemma IdealAlignment.cross (h : IdealAlignment M D) (hot rev : Bool) :
    let c := -integralShear hot rev M
    c.det ≠ 0 ∧ c.det.natAbs ≤ trillBound I D ∧ ∀ i j, (c i j).natAbs ≤ D := by
  have block (i j : Sigma I) :
      (blockDiagonal' (stop rev M) i j).natAbs ≤ D := by
    obtain ⟨i, i'⟩ := i
    obtain ⟨j, j'⟩ := j
    obtain rfl | ne := eq_or_ne i j
    · rw [blockDiagonal'_apply_eq]
      cases rev <;> simpa [stop] using h.2 i i' j'
    · simp [blockDiagonal'_apply_ne _ _ _ ne]
  dsimp only
  rw [det_neg]
  refine ⟨mul_ne_zero (pow_ne_zero _ (by decide)) (det_integralShear_pos hot rev h.1).ne',
    ?_, ?_⟩
  · simpa [trillBound] using (det_integralShear_le hot rev h.2).trans (le_max_right D _)
  · rintro ⟨i,b⟩ ⟨j,c⟩
    simp [integralShear, blockDiagonal_apply]
    split
    · cases hot <;> simp [block]
    · simp

variable [Digit] {K : Region} {X Y C : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C]
  (e : Rack I K X Y C) (σ : Perm X)

private lemma stamp_neg {J : Type} [Fintype J] (m : Matrix J J ℤ) (x : J → Word K) :
    AnnularComparison.stamp K (-m) x = -mv m x := by
  have := DigitWindows.opZ_apply K (-m) x
  rw [DigitWindows.opZ_region] at this
  refine this.trans ?_
  funext _
  simp [mv_apply]

theorem IdealAlignment.ready (h : IdealAlignment M D) (rev : Bool) :
    AnnularComparison.Ready K (e.tabulate σ) e.flat.toEquiv (e.soloist σ false rev M) (trillBound I D) := by
  obtain ⟨a,b,c⟩ := h.cross false rev
  refine ⟨_, a,b,fun i j => (c i j).trans (le_max_left ..), fun x y => ?_⟩
  rw [soloist_false, stamp_neg]
  simp

theorem IdealAlignment.made (h : IdealAlignment M D) (hot rev : Bool) :
    AnnularComparison.Made hot K (e.tabulate σ) e.flat.toEquiv (e.soloist σ hot rev M)
      (trillBound I D) := by
  cases hot
  · exact (h.ready e σ rev).made
  obtain ⟨a,b,_⟩ := h.cross true rev
  refine ⟨_,a,b,fun x y y' => ?_⟩
  rw [soloist_true, soloist_true, stamp_neg, mv_sub]
  simp

/-- A bound on the number of factors in `tune`. -/
def tourBound (J : Type) [Fintype J] (D : ℕ) := Fintype.card J * (2 * D + 1)

omit [Digit] in
theorem tour_le {J : Type} [Fintype J] {len : J → ℕ} {d : ℕ}
    (hl : ∀ j, len j ≤ d) :
    ∑ j, (2 * len j + 1) ≤ tourBound J d := by
  rw [tourBound, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ => by have := hl j; omega

end ArithmeticLayout
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
