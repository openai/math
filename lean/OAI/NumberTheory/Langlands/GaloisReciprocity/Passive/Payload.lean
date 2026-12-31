module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.Denom
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.API
import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.DenomCost

/-!
# Chamber shear payload

From an interpolation chart on a high disk, construct analytic Witt
coefficients representing the readings up to the contact radius
(slightly beyond), after paying our universal denominator.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Passive

open ArithmeticGeometry.Langlands Langlands

/-! ## Polynomial lifts of integral-valued functions on the unit disk

Integral-valued on the disk implies integral coefficients. Thus modulo
the prime a polynomial can be lifted to tilt polynomial.
-/

section
open Polynomial

section
variable {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K] [IsUltrametricDist K]

/-- No roots in closed disk implies constant coefficient strictly dominates. -/
lemma coeff_lt {P : K[X]} (h : ∀ x, ‖x‖ ≤ 1 → P.eval x ≠ 0)
    (n : ℕ) : ‖P.coeff (n + 1)‖ < ‖P.eval 0‖ := by
  induction hd : P.natDegree using Nat.strong_induction_on generalizing P n with
  | h d ih =>
    by_cases hz : P.degree = 0
    · have e : P.coeff (n + 1) = 0 := by
        rw [eq_C_of_degree_eq_zero hz]
        simp
      rw [e, norm_zero]
      exact norm_pos_iff.mpr (h 0 (by simp))
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P hz
    have hna : 1 < ‖a‖ := not_le.mp fun h' => h _ h' ha
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.mpr ha
    have hQ (x) (hx : ‖x‖ ≤ 1) : Q.eval x ≠ 0 :=
      right_ne_zero_of_mul ((eval_mul ..).symm.trans_ne (h x hx))
    have hQ0 := hQ 0 (by simp)
    have hQne : Q ≠ 0 := by rintro rfl; simp at hQ0
    rw [natDegree_mul (X_sub_C_ne_zero _) hQne, natDegree_X_sub_C] at hd
    have hi (j) := ih Q.natDegree (by omega) hQ j rfl
    have hc (j) : ‖Q.coeff j‖ ≤ ‖Q.eval 0‖ := by
      cases j
      · exact le_of_eq (congrArg _ Q.coeff_zero_eq_eval_zero)
      · exact (hi _).le
    rw [mul_comm, coeff_mul_X_sub_C, eval_mul, eval_sub, eval_X, eval_C,
      zero_sub, norm_mul, norm_neg, sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
    rw [norm_neg, norm_mul]
    refine max_lt ((hc n).trans_lt ?_) (mul_lt_mul_of_pos_right (hi _) (zero_lt_one.trans hna))
    exact lt_mul_of_one_lt_right (norm_pos_iff.mpr hQ0) hna

lemma coeff_integral {P : K[X]} (h : ∀ x, ‖x‖ ≤ 1 → ‖P.eval x‖ ≤ 1)
    (n : ℕ) : ‖P.coeff n‖ ≤ 1 := by
  cases n with
  | zero => rw [coeff_zero_eq_eval_zero]; exact h 0 (by simp)
  | succ n =>
    by_contra! h'
    have nr (x) (hx : ‖x‖ ≤ 1) : (P + C (P.coeff (n+1))).eval x ≠ 0 := by
      rw [eval_add, eval_C]
      intro e
      exact ((h x hx).trans_lt h').ne
        (by rw [eq_neg_of_add_eq_zero_left e, norm_neg])
    have k := coeff_lt nr n
    simp only [coeff_add, coeff_C_succ, add_zero, eval_add, eval_C] at k
    exact k.not_ge ((IsUltrametricDist.norm_add_le_max ..).trans
      (max_le ((h 0 (by simp)).trans h'.le) le_rfl))

end

variable {p : ℕ} [Fact p.Prime]

local notation "K♭" => Tilt p (Cp p)

lemma surjective_sharp : Function.Surjective (Tilt.sharp : K♭ → Cp p) := by
  choose f hf using fun y : Cp p ↦ IsAlgClosed.exists_pow_nat_eq y (Fact.out : p.Prime).pos
  exact fun x => ⟨⟨fun n => f^[n] x, fun n => by rw [Function.iterate_succ_apply', hf]⟩, rfl⟩

/-- Lift integral-valued polynomial from the disk to tilt disk mod `p`. -/
lemma polynomial_sharp {P : (Cp p)[X]}
    (h : ∀ z : K♭, ‖z‖ ≤ 1 → ‖P.eval z.sharp‖ ≤ 1) :
    ∃ Q : (K♭)[X], ∀ z : K♭, ‖z‖ ≤ 1 → ‖Q.eval z‖ ≤ 1 ∧
      dist (Q.eval z).sharp (P.eval z.sharp) ≤ (p : ℝ)⁻¹ := by
  have hc : ∀ i, ‖P.coeff i‖ ≤ 1 := by
    apply coeff_integral
    rintro x hx
    obtain ⟨z, rfl⟩ := surjective_sharp x
    rw [Tilt.norm_sharp] at hx
    exact h z hx
  simp only [eval_eq_sum_range (p := P)]
  have hp : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  generalize P.natDegree + 1 = n
  induction n with
  | zero => exact ⟨0, fun _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    obtain ⟨a, ha⟩ := surjective_sharp (P.coeff n)
    refine ⟨Q + C a * X ^ n, fun z hz => ?_⟩
    rw [eval_add, eval_mul, eval_C, eval_pow, eval_X, Finset.sum_range_succ]
    have hb : ‖a * z^n‖ ≤ 1 := by
      rw [norm_mul, norm_pow, ← Tilt.norm_sharp a, ha]
      exact (mul_le_of_le_one_left (by positivity) (hc n)).trans (pow_le_one₀ (by positivity) hz)
    have hm := max_le (hQ z hz).1 hb
    refine ⟨(IsUltrametricDist.norm_add_le_max ..).trans hm, ?_⟩
    apply (dist_triangle_max _ ((Q.eval z).sharp + (a * z^n).sharp) _).trans
    apply max_le
    · rw [dist_eq_norm]
      exact (Tilt.norm_sharp_add_sub_le ..).trans (mul_le_of_le_one_right hp hm)
    · rw [map_mul, map_pow, ha, dist_add_right]
      exact (hQ z hz).2

end

/-! ## Chamber payload -/

open Langlands.WeightMonodromy.Lift Langlands.Digit
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime]

local notation "K♭" => Tilt p (Cp p)

/-- An analytic Witt coefficient on the disk. -/
@[expose] def DiskCoeff (B : K♭ → AinfC p) : Prop :=
  ∃ (x : K♭ → AinfC p) (j : ℤ) (b : AinfC p),
    (∀ i, ∃ Q : (K♭)[X], ∀ z : K♭, ‖z‖ ≤ 1 → ((x z).coeff i).val = Q.eval z) ∧
    ∀ z, B z = b * boxPhi p j (x z)

private lemma deep_to_box {m : ℕ} {q : ℚ} (hq : 0 ≤ q) (x : AinfC p)
    (h : ∀ j < m, Deep p (x.digit j) q) :
    ∃ y, (p : AinfC p)^m ∣ x - boxBracket p q * y := by
  have h' : boxBracket p q ∣
      ∑ j ∈ Finset.range m, WittVector.teichmuller p (x.digit j) * (p : AinfC p)^j := by
    apply Finset.dvd_sum
    intro j hj
    apply dvd_mul_of_dvd_left
    rw [boxBracket_eq]
    apply map_dvd
    apply tilt_dvd
    change _ ≤ ‖(boxTilt p q).val‖
    rw [boxTilt_val p hq, Tilt.norm_scale]
    exact h j (Finset.mem_range.mp hj)
  obtain ⟨y, hy⟩ := h'
  exact ⟨y, by rw [← hy]; exact x.dvd_sub_sum m⟩

private lemma disk_lift {m : ℕ} (P : Fin m → (Cp p)[X])
    (h : ∀ i, ∀ z : K♭, ‖z‖ ≤ 1 → ‖(P i).eval z.sharp‖ ≤ 1) :
    ∃ x : K♭ → AinfC p,
      (∀ i, ∃ Q : (K♭)[X], ∀ z : K♭, ‖z‖ ≤ 1 → ((x z).coeff i).val = Q.eval z) ∧
      ∀ z : K♭, ‖z‖ ≤ 1 → ∀ j : Fin m,
        dist (((x z).coeff j).val.sharp) ((P j).eval z.sharp) ≤ (p : ℝ)⁻¹ := by
  let P' (i : ℕ) := if hi : i < m then P ⟨i,hi⟩ else 0
  have h' (i) : ∀ z : K♭, ‖z‖ ≤ 1 → ‖(P' i).eval z.sharp‖ ≤ 1 := by
    unfold P'
    split
    · exact h _
    · simp
  choose Q hQ using fun i => polynomial_sharp (h' i)
  let x (z : K♭) : AinfC p := WittVector.mk p fun i =>
    if hz : ‖z‖ ≤ 1 then ⟨_, (hQ i z hz).1⟩ else 0
  have hx (i) (z : K♭) (hz : ‖z‖ ≤ 1) : ((x z).coeff i).val = (Q i).eval z := by
    simp [x, hz]
  refine ⟨x, fun i => ⟨_, hx i⟩, fun z hz j => ?_⟩
  rw [hx _ z hz]
  rw [show P j = P' j by simp [P']]
  exact (hQ j z hz).2

/-- Bracket through which the packet matches the label at depth `h`. -/
@[expose] def paid (p : ℕ) [Fact p.Prime] (T : ℝ) (w h : ℕ) : ℚ :=
  (p : ℚ)^move p T w * ((h : ℚ)/2)

lemma paid_large {T t : ℝ} {w c h : ℕ} (ht : 0 ≤ t) (hT : 0 < T)
    (hs : cost p w c * t ≤ T) (hh : 1 ≤ h) :
    p * (t * (h + 1)) < paid p T w h * logP p := by
  rw [paid]
  push_cast
  have s := (cost_safe p ht hT hs).2
  have hh' : (1 : ℝ) ≤ h := Nat.one_le_cast.mpr hh
  calc
    _ = (4*p*t) * (((h : ℝ)+1)/4) := by ring
    _ ≤ (4*p*t) * ((h : ℝ)/2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ < _ := by rw [mul_right_comm _ (_ / _) (logP p)]; gcongr

lemma paid_nonneg (T : ℝ) (w h : ℕ) : 0 ≤ paid p T w h := by
  rw [paid]
  positivity

variable {ι : Type} {A : inertia p → ι → ℤ_[p]} {M : Model p}
  {m w c k H N : ℕ} {T : ℝ}

theorem payload (hT : 0 < T)
    (C : Chart A M m w c k H N)
    (Y : (Cp p)[X])
    (hY : ∀ z : K♭, ‖z‖ ≤ 1 → ‖Y.eval z.sharp‖ < 1)
    (hi : ∀ z : K♭, ‖z‖ ≤ 1 →
      prodDist M.roots (C.f.eval (Y.eval z.sharp)) ≤ radius p c)
    (i : ι) :
    ∃ B : K♭ → AinfC p, DiskCoeff B ∧
      (∀ z, boxBracket p (reserve p T) ∣ B z) ∧
      ∀ z : K♭, ‖z‖ ≤ 1 → ∀ h : ℕ, k ≤ h → h ≤ H →
      prodDist M.roots (C.f.eval (Y.eval z.sharp)) ≤ radius p h →
      ∀ g : inertia p,
      Nearest M.roots (C.f.eval (Y.eval z.sharp)) ((g : Gp p) • M.pi) →
      ∃ y : AinfC p, (p : AinfC p)^m ∣ B z - den p T m * algebraMap _ _ (A g i) -
        boxBracket p (paid p T w h) * y := by
  obtain ⟨x, hx, approx⟩ := disk_lift (fun j => (C.P i j).comp Y) (by
    intro j z hz
    rw [Polynomial.eval_comp]
    exact C.integral _ (hY z hz) (hi z hz) i j)
  simp only [Polynomial.eval_comp] at approx
  obtain ⟨b, hb⟩ := pays_factor p hT m w
  let b' := boxBracket p (reserve p T) * b
  let j := move p T w
  let B z := b' * boxPhi p (j + N) (x z)
  refine ⟨B, ⟨x, _, _, hx, fun _ => rfl⟩,
    fun z => dvd_mul_of_dvd_left (dvd_mul_right _ _) _, ?_⟩
  intro z hz h hk hH hd g hg
  obtain ⟨y, hy⟩ := deep_to_box (m := m) (q := (h:ℚ) / 2)
    (by positivity) _ (by
      push_cast
      exact C.near h hk hH _ (hY z hz) hd g hg i (x z) (approx z hz))
  rw [show Witt.frob ^ N = boxPhi p (N : ℤ) by rw [boxPhi_eq, zpow_natCast]] at hy
  have h' := map_dvd (boxPhi p j) hy
  rw [map_pow, map_natCast, map_sub, map_sub, ← boxPhi_add_apply, map_mul,
    boxPhi_algebraMap, map_mul, boxPhi_boxBracket] at h'
  let a := algebraMap _ (AinfC p) (A g i)
  let u := boxBracket p (paid p T w h)
  let X := boxPhi p (j+N) (x z)
  refine ⟨b' * boxPhi p j y, ?_⟩
  calc
    _ ∣ b' * (X - factor p T w * a - u * boxPhi p j y) -
          (den p T m - factor p T w * b') * a :=
      dvd_sub (dvd_mul_of_dvd_right h' b') (dvd_mul_of_dvd_left hb a)
    _ = b' * X - den p T m * a - u * (b' * boxPhi p j y) := by ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.Passive
