module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Profile
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Euler

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Leaf Tally Zeta DirSeries
open scoped BigOperators

/-- Blend between rational and K. -/
def blend (c x y : ℝ) := c*y + (1-c)*x

variable (K : Type) [Field K] [NumberField K]

lemma one_d : 1 ≤ d K := by
  cash [finrank_pos (R := ℚ) (M := K)] unfold [d]

def Hue (a : ℝ) := -(d K)⁻¹ ≤ a ∧ a ≤ 1

lemma hue_one : Hue K 1 := ⟨by cash [one_d K], le_rfl⟩

variable {K}

lemma Hue.abs {a} (h : Hue K a) : |a| ≤ 1 := by cash [h.1,h.2,one_d K]

variable [IsGalois ℚ K]

lemma gcard : (Fintype.card (Gal(K/ℚ)) : ℝ) = d K := by
  rw [d, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

variable {a b : ℝ}

/-- Identity bias a. -/
def law (ha : Hue K a) : Prob (Gal(K/ℚ)) where
  avg f := a * f 1 + (1-a) * 𝔼 σ, f σ
  avg_const c := by focus_sum; intro; cash
  avg_add f g := by focus_sum; intro; cash
  mul_avg c f := by focus_sum; intro; cash
  avg_mono {f g} h := by
    simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, gcard]
    have le := Finset.single_le_sum (f := fun i => g i - f i)
      (fun i _ => sub_nonneg.mpr (h i)) (Finset.mem_univ 1)
    rw [Finset.sum_sub_distrib] at le
    have : 0 ≤ a + (1-a)/(d K) := by cash [ha.1,ha.2,one_d K]
    cash [h 1,ha.2,d_pos K]

omit [IsGalois ℚ K] in
lemma matchFee_next (g σ : Gal(K/ℚ)) :
    ∑ τ, matchFee g σ τ = 1 := by
  classical
  simp [matchFee]

omit [IsGalois ℚ K] in
lemma matchFee_prev (g τ : Gal(K/ℚ)) :
    ∑ σ, matchFee g σ τ = 1 := by
  classical
  simp [matchFee, ← eq_inv_mul_iff_mul_eq]

lemma law_eq (ha : Hue K a) (f) :
    (law ha).avg f = a * f 1 + (1-a) * ((∑ σ, f σ) / d K) := by
  change a * f 1 + (1-a) * (𝔼 σ, f σ) = _
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, gcard]

lemma match_avg (ha : Hue K a) (hb : Hue K b) (g : Gal(K/ℚ)) :
    d K * (law ha).avg (fun σ => (law hb).avg (matchFee g σ)) =
      blend (a*b) 1 (d K * matchFee g 1 1) := by
  simp_rw [law_eq hb, matchFee_next]
  rw [Prob.avg_add, Prob.avg_const, ← Prob.mul_avg, law_eq, matchFee_prev]
  cash [d_pos K] unfold [blend]

variable {F : Type} [Field F] [NumberField F] (ι : K →+* F)

omit [NumberField F] in
lemma match_step {p} (v : FinEmb F p) (hp : Unram K p) (j : ℕ+) :
    d K * matchFee (step ι v j) 1 1 = coeff K (p,j) := by
  classical
  have iff : step ι v j = 1 ↔ ffac K p ∣ j.val := by
    rw [step, ← orderOf_dvd_iff_pow_eq_one, hp.orderOf_frobeniusAt]
    rfl
  have he : efac K p = 1 := unram_iff_padE.mp hp
  simp only [matchFee, mul_one, iff, coeff, PP.p, PP.k]
  split <;> cash [factor_count K p] unfold [d]

/-- A prime rectangle applied to a pair of bands. -/
def stubs (L : Type) [Field L] (ps : Finset Nat.Primes) (js : Finset ℕ+) (A B : Band) :=
  ∑ p ∈ ps, ∑ j ∈ js, von L (p,j) * A.overlapMu B ((p.val : ℝ)^j.val)

/- Degree times expected saving on one slice is independent of the place. -/
omit [NumberField F] in
lemma slice_avg (ha : Hue K a) (hb : Hue K b)
    (c : Cut) (A B : Band) {p : Nat.Primes} (hp : Unram K p) (v : FinEmb F p) :
    d K * (law ha).avg (fun σ => (law hb).avg (slice ι c A B v σ)) =
      ∑ j ∈ c.js, blend (a*b) (von ℚ (p,j)) (von K (p,j)) *
        A.overlapMu B ((p.val : ℝ)^j.val) := by
  unfold slice
  simp only [← Prob.mul_avg, Prob.avg_sum, ← Prob.avg_mul]
  focus_sum
  intro j
  have h := match_avg ha hb (step ι v j)
  rw [match_step ι v hp] at h
  rw [von, von, coeff_rat]
  simp only [PNT.logp, PP.p]
  cash [log p.val * A.overlapMu B ((p.val : ℝ)^j.val)] unfold [blend]

lemma prob_expect {U V : Type} [Fintype V] (q : Prob U) (f : U → V → ℝ) :
    q.avg (fun x => 𝔼 v, f x v) = 𝔼 v, q.avg (fun x => f x v) := by
  simp_rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul, ← Prob.mul_avg, Prob.avg_sum]

lemma saving_avg (ha : Hue K a) (hb : Hue K b)
    (c : Cut) (A B : Band) :
    d K * (law ha).avg (fun σ => (law hb).avg (saving ι c A B σ)) =
      blend (a*b)
        (stubs ℚ (c.unram K) c.js A B)
        (stubs K (c.unram K) c.js A B) := by
  unfold saving blend stubs
  simp_rw [Prob.avg_sum, prob_expect]
  focus_sum +ae
  intro p hp
  focus_sum [Finset.expect (Finset.univ (α := FinEmb F p))]
  intro v
  rw [slice_avg ι ha hb c A B ((Finset.mem_filter.mp hp).2) v]
  focus_sum; intro; cash unfold [blend]

def pole (A B : Band) := A.ell * B.mu + B.ell * A.mu

/-- Pairing with primes, excluding ramification of K. -/
def pre (K : Type) [Field K] [NumberField K] (c : Cut) (a : ℝ) (A B : Band) :=
  pole A B - blend a
    (stubs ℚ (c.unram K) c.js A B)
    (stubs K (c.unram K) c.js A B)

variable {S : Scene} {P : Setup F S} [Laws P] [Rebates P] [Harvest P] [Spectrum.WAPI]
variable {b : ℝ → Band} {m : ℝ → ℕ} {x : ℝ → Batch P K}
    {c : ℝ → Cut} {t : Finset ℝ} {w : ℝ} {ι}

/-- Master profile inequality before estimates or spectral rewriting. -/
lemma Offered.profile (h : Offered ι b m x c t (rate K b m t) w)
    (a : ℝ → ℝ) (ha : ∀ i ∈ insert 0 t, Hue K (a i)) :
    0 ≤
      (d K * tray (rate K b m t) w x t -
        ∑ i ∈ insert 0 t, m i * (b i).ell * (spanU b m t - south (m i) (b i))) +
      ∑ p ∈ pairs (insert 0 t), m p.1 * (m p.2 : ℝ) *
        pre K (c p.2) (a p.1 * a p.2) (b p.1) (b p.2) := by
  let q (i : ℝ) := if hi : i ∈ insert 0 t then law (ha i hi) else Prob.point 1
  unfold spanU
  rw [← pairs_cross (insert 0 t) (fun i => m i * (b i).ell) (fun i => south (m i) (b i))]
  rw [sub_add_eq_add_sub, sub_nonneg, ← sub_le_iff_le_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.price_avg q) (d_pos K).le)
  focus_sum +ae
  intro p hp
  obtain ⟨hi,hj,_⟩ := mem_pairs.mp hp
  rw [mul_left_comm]
  simp only [q, dite_eq_left hi, dite_eq_left hj]
  rw [saving_avg]
  cash unfold [pre,pole,south]

end OAI.NumberTheory.RankCircuits.DES
