module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Display
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SmallAlias
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Nearby responses in finite spectrum

In the joint pitch law, any linear relation in the signal kernel
holds almost surely. By `small_alias`, near the identity signal this
makes a single step a short step relative to additionally sampled pitches.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

namespace Sector

open ArithmeticIntersections
open scoped Ac ComplexConjugate InnerProductSpace

variable {s : Signal} {k : ℕ}

/-- Extra backward pitches. -/
structure Echoes where
  k : ℕ
  jump : Fin k → ℕ
  δ : ℝ
  pos : 0 < δ

namespace Echoes

def pitchList (e : Echoes) : Fin (e.k+2) → ℤ :=
  Fin.cons 0 (Fin.cons (-1) fun j => -e.jump j)

@[simp] theorem pitch_zero (e : Echoes) : e.pitchList 0 = 0 := by simp [pitchList]
@[simp] theorem pitch_one (e : Echoes) : e.pitchList 1 = -1 := by simp [pitchList]

def sample (e : Echoes) (z : ℂ) (x : ℤ → Trial) : Outcome e.k :=
  (z, fun j => x (e.pitchList j))

theorem measurable_sample (e : Echoes) (z : ℂ) : Measurable (e.sample z) :=
  measurable_const.prodMk (Measurable.of_eval fun _ => measurable_pi_apply _)

def Valid (s : Signal) (e : Echoes) : Prop :=
  ∀ p ∈ s.good, ‖s.rho p 1 - 1‖ < e.δ →
    ∃ c : Fin e.k → ℂ,
      (∀ t, ‖c t‖ ≤ 1/(2*(e.k+2))) ∧
      ∀ i, s.rho p (0-i) - s.rho p (-1-i) = ∑ t, c t * s.rho p (-e.jump t - i)

private theorem close {d} {ξ : Fin d → ℂ} (hd : d ≠ 0) (h : ∀ i, ‖ξ i‖ = 1)
    {z : ℂ} (hz : ∑ j, ξ j = d*z)
    {δ : ℝ} (hp : 0 < δ) (hsmall : ‖z-1‖ < δ^2/(2*d)) (i) :
    ‖ξ i - 1‖ < δ := by
  have step (y : ℂ) : ‖y-1‖^2 = ‖y‖^2 + 1 - 2*y.re := by
    simp [Complex.sq_norm, Complex.normSq_apply]; ring
  have gap : 1-z.re < δ^2/(2*d) := by
    have t := Complex.re_le_norm (1-z)
    rw [norm_sub_rev] at t
    simpa using t.trans_lt hsmall
  have sq := calc
    ‖ξ i-1‖^2 ≤ ∑ j, ‖ξ j-1‖^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖ξ j-1‖) (Finset.mem_univ i)
    _ = (1-z.re)*(2*d) := by
      simp_rw [step, h]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum,hz]
      simp; ring
    _ < δ^2 := (lt_div_iff₀ (by positivity)).mp gap
  exact lt_of_pow_lt_pow_left₀ _ hp.le sq

theorem available (hv : s.Valid) (hs : s.FiniteSpectrum) : ∃ e, Valid s e := by
  obtain ⟨d,hd,sp⟩ := hs
  obtain ⟨k,works⟩ := small_alias d
  obtain ⟨jump,_,δ,hδ,h⟩ := works (1/(2*(k+2))) (by positivity)
  refine ⟨⟨k,jump,δ^2/(2*d),by positivity⟩, ?_⟩
  intro p hp small
  obtain ⟨ξ,unit,hξ⟩ := sp p hp
  have near : ‖s.rho p (-1) - 1‖ < δ^2/(2*d) := by
    rw [hv.symmetric _ hp, ← map_one (starRingEnd ℂ), ← map_sub, RCLike.norm_conj]
    exact small
  obtain ⟨c,hc,eq⟩ := h (fun i => ξ i ^ (-1 : ℤ))
    (close hd (fun i => by simp [unit]) (hξ _) hδ near)
  refine ⟨c,hc,fun i => ?_⟩
  change _ = ∑ t, c t * s.rho p (-jump t - i)
  apply mul_left_cancel₀ (show (d : ℂ) ≠ 0 by exact_mod_cast hd)
  rw [mul_sub, ← hξ, ← hξ, Finset.mul_sum]
  simp_rw [mul_left_comm (d : ℂ) (c _), ← hξ, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin k)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ne : ξ j ≠ 0 := norm_ne_zero_iff.mp ((unit j).trans_ne one_ne_zero)
  simp_rw [zpow_sub₀ ne]
  rw [zpow_zero, ← sub_div, eq j, Finset.sum_div]
  exact Finset.sum_congr rfl fun t _ => by simp [← mul_div_assoc]

private theorem echo {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (X : ℤ → E) (j : Fin k → ℤ) (c : Fin k → ℂ)
    (h : ∀ i, ⟪X i, X 0⟫_ℂ - ⟪X i, X (-1)⟫_ℂ = ∑ t, c t * ⟪X i, X (j t)⟫_ℂ) :
    X 0 - X (-1) = ∑ t, c t • X (j t) := by
  let r := X 0 - X (-1) - ∑ t, c t • X (j t)
  have perp i : ⟪X i,r⟫_ℂ = 0 := by
    simp only [r, inner_sub_right, inner_sum, inner_smul_right, h, sub_self]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change ⟪_,r⟫_ℂ = 0
  simp [inner_sub_left, sum_inner, inner_smul_left, perp]

private theorem echo_meas {μ : Measure (ℤ → Trial)} (g : ℤ → ℤ → ℂ)
    (z : ℂ) (gz : ∀ i, z * g i i ≠ 0)
    (cov : ∀ n i j, (∫ x, conj (x i n) * x j n ∂μ) = z * g i j)
    (j : Fin k → ℤ) (c : Fin k → ℂ)
    (rel : ∀ i, g i 0 - g i (-1) = ∑ t, c t * g i (j t)) :
    ∀ᵐ x ∂μ, x 0 - x (-1) = ∑ t, c t • x (j t) := by
  suffices ∀ n, ∀ᵐ x ∂μ, x 0 n - x (-1) n = ∑ t, c t • x (j t) n by
    filter_upwards [ae_all_iff.mpr this] with x hx
    ext1 n
    simpa using hx n
  intro n
  have m (i) : MemLp (fun x => x i n) 2 μ := by
    have ha : Integrable (fun x => conj (x i n) * x i n) μ :=
      by_contra fun h => gz i ((cov n i i).symm.trans (integral_undef h))
    have hf : Continuous (fun x : ℤ → Trial => x i n) :=
      (show Continuous (fun y : Trial => y n) from continuous_apply n).comp (continuous_apply i)
    rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
    simpa [pow_two] using ha.norm
  let X i := (m i).toLp _
  have ae i : ∀ᵐ x ∂μ, X i x = x i n := (m i).coeFn_toLp
  have en i i' : ⟪X i,X i'⟫_ℂ = z * g i i' := by
    rw [L2.inner_def, ← cov n]
    refine integral_congr_ae ?_
    filter_upwards [ae i, ae i'] with x a b
    simp [a,b,mul_comm]
  let v t := c t • X (j t)
  have eq : X 0 - X (-1) = ∑ t, v t := by
    apply echo
    intro i
    simp_rw [en]
    rw [← mul_sub, rel, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  have av t : ∀ᵐ x ∂μ, v t x = c t • x (j t) n := by
    filter_upwards [Lp.coeFn_smul (c t) (X (j t)), ae (j t)] with x a b
    simpa [v,b] using a
  have sub := Lp.coeFn_sub (X 0) (X (-1))
  rw [eq] at sub
  filter_upwards [ae 0, ae (-1), ae_all_iff.mpr av, sub,
    Lp.coeFn_finsetSum Finset.univ v] with x a b d h e
  simpa [a,b,d] using h.symm.trans e

private theorem cs (c y : Fin k → ℂ) (hc : ∀ t, ‖c t‖ ≤ 1 / (2*(k+2))) :
    2 * (k+2) * ‖∑ t, c t * y t‖^2 ≤ ∑ t, ‖y t‖^2 := by
  let d : ℝ := 2 * (k+2)
  have p : 0 < d := by unfold d; positivity
  have q : d * (∑ t, ‖c t‖^2) ≤ 1 := calc
    _ ≤ d * ∑ _ : Fin k, (1/d)^2 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hc t) _) p.le
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      dsimp only [d]
      linarith [Nat.cast_nonneg (α := ℝ) k]
  calc
    _ ≤ d * (∑ t, ‖c t‖ * ‖y t‖)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (by simpa using norm_sum_le Finset.univ (fun t => c t * y t)) _) p.le
    _ ≤ _ := le_trans
      (mul_le_mul_of_nonneg_left
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun t => ‖c t‖) (fun t => ‖y t‖)) p.le)
      (by rw [← mul_assoc]; exact mul_le_of_le_one_left (Finset.sum_nonneg fun t _ => sq_nonneg ‖y t‖) q)


variable {e : Echoes} {p : Nat.Primes}

private theorem of_cov (hv : s.Valid) (h : Valid s e) (hp : p ∈ s.good)
    {μ : Measure (ℤ → Trial)} {z : ℂ} (hz : z ≠ 0)
    (cov : ∀ n i j, (∫ x, conj (x i n) * x j n ∂μ) = z * s.rho p (j-i)) :
    ∀ᵐ x ∂μ, ‖s.rho p 1 - 1‖ < e.δ → shortStep (e.sample (s.rho p 1) x) := by
  by_cases small : ‖s.rho p 1 - 1‖ < e.δ
  swap
  · exact .of_forall fun _ hs => (small hs).elim
  obtain ⟨c,hc,rel⟩ := h _ hp small
  filter_upwards [echo_meas (fun i j => s.rho p (j-i)) z (by simp [hv.zero _ hp,hz])
    cov _ c rel] with x hx
  intro _ f
  simp only [sample, pitch_zero, pitch_one]
  rw [← map_sub,hx,map_sum]
  simp_rw [map_smul,smul_eq_mul]
  refine (cs c (fun t => f (x (-e.jump t))) hc).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [pitchList]
  linarith [sq_nonneg ‖f (x 0)‖, sq_nonneg ‖f (x (-1))‖]


theorem graph (hv : s.Valid) (h : Valid s e) (hp : p ∈ s.good)
    {R : Arith} {P : PrimePlaces R} {L : ℝ} {σ : Measure Trial}
    {t : SlotTape R L Trial} (v : t.Valid P s.good σ) [(P.spec p).Good]
    (c : t.Calibrated P s) {B : Box L} (fit : B.mass < t.width)
    {ν} (w : t.Hours P s.good p B ν) :
    ∀ᵐ x ∂ν ⊤, ‖s.rho p 1 - 1‖ < e.δ → shortStep (e.sample (s.rho p 1) x) := by
  have pos := mul_pos v.mult_pos B.mass_pos
  refine of_cov hv h hp (z := ((t.mult * B.mass : ℝ) : ℂ)) (by exact_mod_cast pos.ne') ?_
  intro n i j
  obtain ⟨C,r,reads⟩ := SlotTape.exists_reads (B := pitch B p i) (t := t)
    hp (j-i) (by rwa [pitch_mass])
  have co : Continuous (fun xy : Trial × Trial => conj (xy.1 n) * xy.2 n) := by fun_prop
  refine (integral_map (measurable_two i j).aemeasurable co.aestronglyMeasurable).symm.trans ?_
  rw [w.pair v reads, integral_smul_nnreal_measure, c.moment reads]
  change ((t.mult * B.mass).toNNReal : ℝ) • s.rho p (j-i) = _
  rw [Real.coe_toNNReal _ pos.le,Complex.real_smul]

end Echoes
end Sector
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
