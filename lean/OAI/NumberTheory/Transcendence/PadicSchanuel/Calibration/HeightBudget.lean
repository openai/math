module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale.PowerBounds
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.CoordinateHeights
import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.HeightClosure

/-!
# Simultaneous height bounds at all places

A product-formula mean bounds the average expenditure needed for the raw
torus coordinates. The scaled logarithmic bounds grow slower than the
prescribed powers.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Places.Law
open Meromorphic.Build Polynomial Real

public lemma exists_height_upper_bound {x : ℂ} (hx : IsAlgebraic ℚ x) :
    ∃ C : ℝ, ∀ μ : Law, μ.h x ≤ C := by
  obtain ⟨Q, hQ, ev⟩ := hx.isIntegral
  have h : Managed.Full (fun _ => x) := by
    apply Managed.roots (fun _ => algebraMap ℚ ℂ) (fun q => Managed.ratCast q) hQ
    intro i
    exact (eval_map _ _).trans ev
  obtain ⟨C, -, bd⟩ := (Managed.full_iff _).mp h
  exact ⟨C, fun μ => by simpa using bd 0 μ⟩

public lemma h_natCast_le (μ : Law) (n : ℕ) : μ.h n ≤ log n := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp
  rw [← one_mul (log _), ← μ.mean_a, ← mean_mul_const]
  have h : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  refine μ.h_le (LogBoundedOn.a.mul_const _) (fun v => mul_nonneg v.a_nonneg h) ?_
  intro v
  simpa using v.int_le n

public lemma mean_abs_log (μ : Law) (x : ℂ) :
    μ.mean (fun v => |v.log x|) = 2 * μ.h x := by
  have e (v : Place) : |v.log x| = 2 * max (v.log x) 0 - v.log x := by
    rcases le_total 0 (v.log x) with h|h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  simp_rw [e]
  rw [mean_sub, mean_log, mean_const_mul, h, sub_zero]

end OAI.NumberTheory.Transcendence.Schanuel.Places.Law

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open OAI.NumberTheory.Transcendence.Schanuel.Places Filter

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}

variable (A : Preset B)

public lemma Preset.height_raw (q) :
    C.Rate (fun i => (P.μ i).toLaw.h (A.raw i q)) (premium C.a q) := by
  have two : C.Sub (fun i => (P.μ i).toLaw.h 2) :=
    (C.sub_const (Real.log 2)).of_le (.of_forall fun i =>
      ⟨(P.μ i).toLaw.h_nonneg _, by simpa using (P.μ i).toLaw.h_natCast_le 2⟩)
  cases q with
  | x j => exact P.b_height _
  | t =>
    obtain ⟨K, h⟩ := Law.exists_height_upper_bound B.tc_alg
    exact (C.sub_const K).of_le (.of_forall fun i =>
      ⟨(P.μ i).toLaw.h_nonneg _, h _⟩)
  | u => simpa [raw, premium] using (C.sub_const (0:ℝ))
  | j =>
    exact A.J_log.of_le (.of_forall fun i =>
      ⟨(P.μ i).toLaw.h_nonneg _, (P.μ i).toLaw.h_natCast_le _⟩)
  | c =>
    exact B.D_log.of_le (.of_forall fun i =>
      ⟨(P.μ i).toLaw.h_nonneg _,
        ((P.μ i).toLaw.h_inv _).le.trans ((P.μ i).toLaw.h_natCast_le _)⟩)
  | b | v | w => exact two

public lemma Preset.budget (N : I → ℕ) (hN : C.Sub (fun i => Real.log (N i))) :
    ∃ R : I → Place → ℝ, C.Sub (fun i => (P.μ i).toLaw.mean (R i)) ∧
      ∀ᶠ i in C.U, Light (R i) ∧ ∀ v, Envelope A i (N i) v (R i v) (R i v) := by
  obtain ⟨β, bs, hb⟩ := B.budget
  let fee i (v : Place) q := |v.log (A.raw i q)| / C.k i ^ premium C.a q
  refine ⟨fun i v => β i v + v.a + |v.log (N i)| + ∑ q, fee i v q, ?_, ?_⟩
  · simp_rw [mean_add, Law.mean_a, Law.mean_abs_log, mean_sum, fee,
      mean_div_const, Law.mean_abs_log]
    have nn : C.Sub (fun i => (P.μ i).toLaw.h (N i)) :=
      hN.of_le (.of_forall fun i =>
        ⟨(P.μ i).toLaw.h_nonneg _, (P.μ i).toLaw.h_natCast_le _⟩)
    apply ((bs.add (C.sub_const 1)).add (nn.const_mul 2)).add
    apply GrowthScale.rate_sum
    intro q _
    simpa only [sub_self] using
      ((A.height_raw q).const_mul 2).div (C.rpow_powerLowerBound (premium C.a q))
  filter_upwards [hb] with i hi
  refine ⟨((hi.1.add .a).add (.abs (.log _))).add
    (.sum _ fun _ _ => .div_const (.abs (.log _)) _), ?_⟩
  intro v
  have b := (hi.2 v).1
  have a := v.a_nonneg
  have n := abs_nonneg (v.log (N i))
  have fn q : 0 ≤ fee i v q := div_nonneg (abs_nonneg _) (C.kpow_pos ..).le
  have sn : 0 ≤ ∑ q, fee i v q := Finset.sum_nonneg fun _ _ => fn _
  have cost q :
      |v.log (A.raw i q)| ≤ (β i v + v.a + |v.log (N i)| + ∑ q, fee i v q)
        * C.k i ^ premium C.a q :=
    (div_le_iff₀ (C.kpow_pos ..)).mp <|
      le_add_of_nonneg_of_le (by positivity) (Finset.single_le_sum
        (f := fee i v) (fun _ _ => fn _) (Finset.mem_univ q))
  exact ⟨by positivity, le_rfl, by linarith, by linarith,
    fun j h => ((hi.2 v).2 j h).trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)),
    fun q => (le_abs_self _).trans (cost q), fun q => (neg_le_abs _).trans (cost q)⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
