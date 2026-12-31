module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.LeftMarginal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
public import OAI.NumberTheory.Langlands.PNT.Relative

/-!
# Pooling rectangular contacts

Used for Pitch balance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Rectangular

open LeftMarginal PNT ArithmeticIntersections Real Set TimeGroup

variable {K : Sky} {b : ℝ} (L H : Box b)

/-- Pool of all primes whose jump lengths lie in the closed difference window. -/
def pool := primes.window (Icc (H.band.lo-L.band.hi) (H.band.hi-L.band.lo))

theorem mem_pool (p : Nat.Primes) :
    p ∈ pool L H ↔
      H.band.lo-L.band.hi ≤ primes.L p ∧ primes.L p ≤ H.band.hi-L.band.lo :=
  primes.mem_window bddAbove_Icc

variable (z : K.Z)
private abbrev tm (x : K.Z) := x.1.toAdd

open scoped Classical in
private theorem profile :
    L.profile z = if tm z ∈ L.band.region then L.age else 0 := by
  rw [Box.profile, Box.bar, Profile.coe_bar, max_eq_left L.pos.le]
  simp [indicator, FBand.region, tm]

private theorem support (h : L.profile z ≠ 0) : tm z ∈ L.band.region := by
  contrapose! h
  rw [profile, ite_eq_right h]

variable (w : Nat.Primes → ℝ) {d A δ ε : ℝ}

private theorem low_eq (hz : tm z ∈ L.band.region) :
    ∑ p ∈ pool L H, w p * ratio ⟨p,1,.low⟩ H.profile z =
      (exp (tm z) * H.age) *
        primes.total w (Ioc (H.band.lo - tm z) (H.band.hi - tm z)) := by
  rw [Size.total, Finset.mul_sum]
  refine sum_extend bddAbove_Ioc ?_ ?_
  · intro p hp
    rw [mem_pool]
    constructor <;> linarith [hz.1,hz.2,hp.1,hp.2]
  intro p _
  let u (k : K.G) := z * Shot.jump ⟨p,1,.low⟩ K k
  have hi (k) : tm (u k) ∈ H.band.region ↔
      primes.L p ∈ Ioc (H.band.lo - tm z) (H.band.hi - tm z) := by
    simp [tm,u,Shot.jump,FBand.region,sub_lt_iff_lt_add,le_sub_iff_add_le, add_comm]
  constructor <;> intro hp
  · rw [ratio_const (c := exp (tm z) * p.val * H.age)]
    · rw [pow_one, primes_L, smul_eq_mul]
      have h : (p.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
      field_simp
    · intro k
      change scale (u k) * H.profile (u k) = _
      rw [profile, ite_eq_left ((hi k).mpr hp)]
      simp only [u,Shot.jump,scale_mul,Sky.scale_disp,pow_one]; rfl
  · rw [ratio_const (c := 0), mul_zero, mul_zero]
    intro k
    apply (zero ..).mpr
    exact not_ne_iff.mp (fun hn => hp ((hi k).mp (support _ _ hn)))

private theorem high_eq (hz : tm z ∈ H.band.region) :
    ∑ p ∈ pool L H, w p * ratio ⟨p,1,.high⟩ L.profile z =
      L.age * primes.mass w (Ico (tm z - L.band.hi) (tm z - L.band.lo)) := by
  rw [Size.mass, Finset.mul_sum]
  refine sum_extend bddAbove_Ico ?_ ?_
  · intro p hp
    rw [mem_pool]
    constructor <;> linarith [hz.1,hz.2,hp.1,hp.2]
  intro p _
  let u (k : K.G) := z * Shot.jump ⟨p,1,.high⟩ K k
  have hi (k) : tm (u k) ∈ L.band.region ↔
      primes.L p ∈ Ico (tm z - L.band.hi) (tm z - L.band.lo) := by
    have e : tm (u k) = tm z - primes.L p := by simp [tm,u,Shot.jump,sub_eq_add_neg]
    rw [e]
    exact (and_congr lt_sub_comm sub_le_comm).trans and_comm
  constructor <;> intro hp
  · rw [ratio_const (c := L.age)]
    · rw [pow_one, primes_L, primes_q, smul_eq_mul]; ring
    · intro k
      change L.profile (u k) = _
      rw [profile, ite_eq_left ((hi k).mpr hp)]
  · rw [ratio_const (c := 0), mul_zero, mul_zero]
    intro k
    apply (zero ..).mpr
    exact not_ne_iff.mp (fun hn => hp ((hi k).mp (support _ _ hn)))

open _root_.MeasureTheory

variable {w} (hg : A ≤ H.band.lo - L.band.hi)
  (hw : Fine w d A δ ε)
  (f : Profile K.G)
include hg hw

omit hg hw in
private theorem scaled {c m n t : ℝ}
    (hc : 0 ≤ c) (he : c*n = m)
    (h : |t - n*d| ≤ ε*n) :
    |c*t - d*m| ≤ ε*m := by
  rw [← he, mul_comm d, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hc, mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left h hc

theorem low (hl : δ ≤ H.band.len)
    (hf : ∀ᵐ z ∂K.κ, f z ≤ L.profile z) :
    |(∑ p ∈ pool L H, w p * K.contact p 1 f H.profile)
      - d * (f.mass * H.moment)| ≤ ε * (f.mass * H.moment) := by
  rw [mul_left_comm d, mul_left_comm ε]
  refine weighted (D := fun p => ⟨p,1,.low⟩) (s := .low) (fun _ _ => rfl) ?_
  filter_upwards [hf] with z hz h
  have ht := support L z (((f.nonneg z).lt_of_ne h.symm).trans_le hz).ne'
  rw [low_eq L H z w ht]
  refine scaled (mul_nonneg (exp_pos _).le H.pos.le) ?_
    (hw.total (.Ioc (by linarith [H.band.lt])) (by linarith [ht.2]) (by unfold FBand.len at hl; linarith))
  rw [Box.moment, FBand.moment, FBand.upper, FBand.lower, mul_comm (exp _) H.age,
    mul_assoc, mul_sub (exp _), ← exp_add, ← exp_add]
  simp

theorem high (hl : δ ≤ L.band.len)
    (hf : ∀ᵐ z ∂K.κ, f z ≤ H.profile z) :
    |(∑ p ∈ pool L H, w p * K.contact p 1 L.profile f)
      - d * (L.mass * f.moment)| ≤ ε * (L.mass * f.moment) := by
  rw [mul_comm L.mass, mul_left_comm d, mul_left_comm ε]
  refine weighted (D := fun p => ⟨p,1,.high⟩) (s := .high) (fun _ _ => rfl) ?_
  filter_upwards [hf] with z hz h
  have ht := support H z (((f.nonneg z).lt_of_ne h.symm).trans_le hz).ne'
  rw [high_eq L H z w ht]
  refine scaled L.pos.le ?_
    (hw.mass (.Ico (by linarith [L.band.lt])) (by linarith [ht.1]) (by unfold FBand.len at hl; linarith))
  rw [Box.mass, FBand.len]
  ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.Rectangular
