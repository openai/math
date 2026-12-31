module

public import OAI.NumberTheory.Langlands.Reel.Basic
public import OAI.NumberTheory.Langlands.PrimePhaseSpace

/-!
# Phase notation for a reel

`record` is the finite label for readings (**inverse** input).
`blur` is the compact displacement **before** taking inverse.
`flag` is the sheet Frobenius as a time-group element. Thus
`record` of a flag corresponds to geometric Frobenius.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  (C : Reel K) (k : ℕ) {p : Nat.Primes}

/-- Reading label (inverse input). -/
def record (z : TimeGroup (C.G k)) : C.A k := (C.label k z.2)⁻¹

/-- Projection to base time group. -/
def blur : TimeGroup (C.G k) →ₜ* TimeGroup C.base.G := TimeGroup.map (C.tr k)

/-- Arithmetic sheet Frobenius. -/
def flag (w : Phase (C.G k) p) : TimeGroup (C.G k) :=
  phaseStep p (phaseFrob (C.phi k p) w)

/-- Relative leg. -/
abbrev leg (n : ℤ) (z : PhasePair (C.G k) p) : TimeGroup (C.G k) :=
  phaseLeg (C.phi k p) n z

@[fun_prop] theorem continuous_record : Continuous (C.record k) := by unfold record; fun_prop

@[fun_prop] theorem continuous_flag : Continuous (C.flag k (p := p)) := by
  unfold flag phaseStep; fun_prop

@[simp] theorem record_one : C.record k 1 = 1 := by simp [record]

@[simp] theorem record_inv (z) : C.record k z⁻¹ = (C.record k z)⁻¹ := by simp [record]

@[simp] theorem record_mul (y z) :
    C.record k (y * z) = C.record k z * C.record k y := by simp [record]

@[simp] theorem record_zpow (z) (n : ℤ) : C.record k (z ^ n) = C.record k z ^ n := by
  simp [record]

@[simp] theorem blur_fst (z) : (C.blur k z).1 = z.1 := rfl

@[simp] theorem flag_time (w : Phase (C.G k) p) :
    (C.flag k w).1.toAdd = logPrime p := rfl

theorem flag_eq (w : Phase (C.G k) p) :
    C.flag k w = w.val * phaseStep p (C.phi k p) * w.val⁻¹ := by
  refine Prod.ext ?_ rfl
  change _ = (_ * _ : TimeGroup (C.G k)).1 * (w.val.1)⁻¹
  rw [Prod.fst_mul, mul_comm w.val.1, mul_inv_cancel_right]
  rfl

theorem dye_record (z) :
    C.dye k (C.record k z) = (C.paint (C.blur k z).2)⁻¹ := by
  rw [record, map_inv, dye_label]; rfl

theorem dye_record_eq_one (z) :
    C.dye k (C.record k z) = 1 ↔ C.paint (C.blur k z).2 = 1 := by
  rw [dye_record, inv_eq_one]

theorem split_iff_paint (w : Phase (C.G k) p) (hp : p ∈ C.good) :
    p ∈ C.split ↔ C.paint (C.blur k (C.flag k w)).2 = 1 := by
  change _ ↔ C.paint (C.tr k (w.val.2 * _ * _)) = 1
  simp [mem_split, hp, mul_inv_eq_one, mul_eq_left]

theorem split_iff_dye (w : Phase (C.G k) p) (hp : p ∈ C.good) :
    p ∈ C.split ↔ C.dye k (C.record k (C.flag k w)) = 1 := by
  rw [dye_record_eq_one, ← split_iff_paint _ _ _ hp]

theorem paint_flag (w : Phase (C.G k) p) (hp : p ∈ C.split) :
    C.paint (C.blur k (C.flag k w)).2 = 1 := (C.split_iff_paint k w hp.1).mp hp

theorem dye_flag (w : Phase (C.G k) p) (hp : p ∈ C.split) :
    C.dye k (C.record k (C.flag k w)) = 1 := (C.split_iff_dye k w hp.1).mp hp

theorem flag_zpow (w : Phase (C.G k) p) (m : ℤ) :
    C.flag k w ^ m = w.val * phaseStep p (C.phi k p) ^ m * w.val⁻¹ := by
  rw [flag_eq]
  exact (map_zpow (MulAut.conj w.val) (phaseStep p (C.phi k p)) m).symm

theorem leg_add_left (m n : ℤ) (z : PhasePair (C.G k) p) :
    C.leg k (m+n) z = C.flag k z.1 ^ m * C.leg k n z := by
  simp [leg, phaseLeg, flag_zpow, zpow_add, mul_assoc]

theorem leg_add_right (n m : ℤ) (z : PhasePair (C.G k) p) :
    C.leg k (n+m) z = C.leg k n z * C.flag k z.2 ^ m := by
  simp [leg, phaseLeg, flag_zpow, zpow_add, mul_assoc]

theorem leg_flag (n : ℤ) (z : PhasePair (C.G k) p) :
    C.leg k n z * C.flag k z.2 = C.flag k z.1 * C.leg k n z := by
  simpa only [leg_add_left _ _ 1 n, leg_add_right _ _ n 1, zpow_one] using
    congrArg (fun i => C.leg k i z) (add_comm n 1)

theorem record_leg_flag (n : ℤ) (z : PhasePair (C.G k) p) :
    C.record k (C.flag k z.2) * C.record k (C.leg k n z) =
      C.record k (C.leg k n z) * C.record k (C.flag k z.1) := by
  simp_rw [← record_mul, leg_flag]

end OAI.NumberTheory.Langlands.Reel
