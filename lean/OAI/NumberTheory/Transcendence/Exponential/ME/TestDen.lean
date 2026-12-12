module

public import OAI.NumberTheory.Transcendence.Exponential.ME.PairDen

/-! # Denominators for test jets

Multiply the frame series, applying our compatible schedule.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den

open PowerSeries

private lemma upgrade {a b : ℕ} {z : ℂ} (d : a ∣ b)
    (h : IsIntegral ℤ (a*z)) : IsIntegral ℤ (b*z) := by
  obtain ⟨k,rfl⟩ := d
  rw [mul_comm a, Nat.cast_mul, mul_assoc]
  exact (isIntegral_natCast _).mul h

def Good (m r : ℕ) (f : PowerSeries ℂ) :=
  ∀ n, IsIntegral ℤ (den m r n * coeff n f)

variable {m r s : ℕ} {f g : PowerSeries ℂ}

lemma Good.mono (hf : Good m r f) (h : r ≤ s) : Good m s f :=
  fun n => upgrade (den_mono h) (hf n)

lemma Good.add (hf : Good m r f) (hg : Good m r g) : Good m r (f+g) := by
  intro n
  rw [map_add, mul_add]
  exact (hf n).add (hg n)

lemma Good.mul (hf : Good m r f) (hg : Good m s g) : Good m (r+s) (f*g) := by
  intro n
  rw [coeff_mul, Finset.mul_sum]
  refine IsIntegral.sum _ fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp]
  refine upgrade (den_add ..) ?_
  rw [Nat.cast_mul, mul_mul_mul_comm]
  exact (hf _).mul (hg _)

lemma goodC (m : ℕ) {z : ℂ} (hz : IsIntegral ℤ z) : Good m 0 (C z) := by
  intro n
  refine (isIntegral_natCast _).mul ?_
  rw [coeff_C]
  exact iteInduction (fun _ => hz) (fun _ => isIntegral_zero)

lemma goodX (m : ℕ) : Good m 0 X := by
  intro n
  refine (isIntegral_natCast _).mul ?_
  rw [coeff_X]
  exact iteInduction (fun _ => isIntegral_one) (fun _ => isIntegral_zero)

lemma Good.pow (hf : Good m r f) (k : ℕ) : Good m (k*r) (f^k) := by
  induction k with
  | zero => simpa using goodC m isIntegral_one
  | succ n ih =>
    rw [Nat.succ_mul, pow_succ]
    exact ih.mul hf

open FrameState

lemma columns {F : FrameState} (h : F.Clears m) {k d : ℕ} (c : Col k d) :
    Good m (8*d) (F.colSeries c) := by
  have ha : Good m 0 F.aSeries := by rw [aSeries]; exact goodC m h.a
  have hb : Good m 0 F.bSeries := by
    rw [bSeries]
    have t := (goodC m ((h.b.pow 2).sub (h.a.pow 3))).mul (goodX m)
    rw [zero_add] at t
    exact (goodC m h.b).add t
  have hx : Good m 1 F.xSeries := by
    intro n; rw [xSeries, coeff_mk]; exact (pair_clear h n).1
  have hy : Good m 1 F.ySeries := by
    intro n; rw [ySeries, coeff_mk]; exact (pair_clear h n).2
  rw [colSeries, Col.val]
  refine ((((ha.pow c.b).mul (hb.pow c.a)).mul (hx.pow c.x)).mul (hy.pow c.e)).mono ?_
  simpa [c.fiber_degree] using
    (show fiberDegree c.1 ≤ 8*d by unfold fiberDegree; omega)

theorem tests {F : FrameState} (h : F.Clears m) {k d L : ℕ}
    (Q : ArrayCoeff k d L) (r : ℕ) :
    Good m (8*d) (F.testSeries Q r) := by
  intro n
  rw [testSeries, map_sum, Finset.mul_sum]
  refine IsIntegral.sum _ fun c _ => ?_
  have h' := (goodC m (isIntegral_intCast (Q.test r c))).mul (columns h c)
  rw [zero_add] at h'
  exact h' n

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den
