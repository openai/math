module

public import OAI.Yamabe.Sobolev.WeightedModes
public import OAI.Yamabe.Sobolev.Eval

namespace OAI

/-!
# Flat Sobolev products: estimate in coefficient space

We estimate convolution of two sequences in weighted ℓ², including
convolutions with some indices sign-reversed. The resulting Hartley
convolution operation `Modes.bilin` represents pointwise product with
any bounded bilinear map (see `Product`).
-/

noncomputable section
open Filter Topology

namespace Yamabe.Sobolev.Modes

variable {ι E F G : Type*} [Fintype ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {s t : ℝ}

-- If output frequency is at most the sum of the two input frequencies,
-- put all output derivatives on whichever input is larger.
lemma frequencyWeight_conv {k m n : ι → ℤ}
    (h : ‖k‖ ≤ ‖m‖ + ‖n‖) (ht : 0 ≤ t) (hts : t ≤ s) :
    frequencyWeight t k ≤ (2 : ℝ) ^ t * (frequencyWeight (-s) m + frequencyWeight (-s) n) * frequencyWeight s m * frequencyWeight t n := by
  have hm := frequencyWeight_pos s m
  have hn := frequencyWeight_pos t n
  have scale (i : ι → ℤ) (hi : ‖k‖ ≤ 2 * ‖i‖) :
      frequencyWeight t k ≤ (2 : ℝ) ^ t * frequencyWeight t i := by
    rw [frequencyWeight, frequencyWeight, ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) ht
  rcases le_total ‖m‖ ‖n‖ with mn | nm
  · calc
      _ ≤ _ := scale n (by linarith)
      _ = (2:ℝ) ^ t * frequencyWeight (-s) m * frequencyWeight s m * frequencyWeight t n := by
        rw [mul_assoc _ (frequencyWeight (-s) m), ← frequencyWeight_add, neg_add_cancel, frequencyWeight_zero, mul_one]
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (frequencyWeight_pos _ _).le
  · have ratio : frequencyWeight (t-s) m ≤ frequencyWeight (t-s) n :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
    calc
      _ ≤ _ := scale m (by linarith)
      _ = (2:ℝ) ^ t * frequencyWeight (t-s) m * frequencyWeight s m := by
        rw [mul_assoc, ← frequencyWeight_add, sub_add_cancel]
      _ ≤ (2:ℝ) ^ t * frequencyWeight (t-s) n * frequencyWeight s m := by gcongr
      _ = (2:ℝ) ^ t * frequencyWeight (-s) n * frequencyWeight s m * frequencyWeight t n := by
        rw [sub_eq_add_neg, frequencyWeight_add]; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (frequencyWeight_pos _ _).le

omit [NormedSpace ℝ G] in
lemma conv_cs {κ : Type*} [CompleteSpace G] (f : κ → G)
    (d u : κ → ℝ) (hd : Summable (fun m => d m ^ 2))
    (hu : Summable (fun m => u m ^ 2))
    {σ : κ → κ} (hσ : Function.Injective σ)
    {w C : ℝ} (hw : 0 < w)
    (hf : ∀ m, w * ‖f m‖ ≤ C * ((d m + d (σ m)) * u m)) :
    Summable f ∧
      (w * ‖∑' m, f m‖) ^ 2 ≤
        (C^2 * (4 * (∑' m, d m ^ 2))) * ∑' m, u m ^ 2 := by
  classical
  let D := 4 * (∑' m, d m ^ 2)
  let U := ∑' m, u m ^ 2
  have hd0 : 0 ≤ D := mul_nonneg (by norm_num) (tsum_nonneg fun _ => sq_nonneg _)
  have bd (s : Finset κ) : (w * ∑ m ∈ s, ‖f m‖) ^ 2 ≤ (C^2 * D) * U := by
    have hd' : ∑ m ∈ s, (d m + d (σ m)) ^ 2 ≤ D := by
      refine (Finset.sum_le_sum (fun m _ => add_sq_le (a := d m) (b := d (σ m)))).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have h₁ := hd.sum_le_tsum s (fun _ _ => sq_nonneg _)
      have h₂ := hd.sum_le_tsum (s.image σ) (fun _ _ => sq_nonneg _)
      rw [Finset.sum_image hσ.injOn] at h₂
      unfold D
      linarith only [h₁,h₂]
    have hf' := Finset.sum_le_sum (s := s) (fun m _ => hf m)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hf'
    refine (pow_le_pow_left₀ (mul_nonneg hw.le (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      hf' 2).trans ?_
    rw [mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (Finset.sum_mul_sq_le_sq_mul_sq s (fun m => d m + d (σ m)) u).trans ?_
    exact mul_le_mul hd' (hu.sum_le_tsum s (fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) hd0
  have hnorm : Summable (fun m => ‖f m‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) fun s =>
      (le_div_iff₀' hw).mpr (Real.le_sqrt_of_sq_le (bd s))
  refine ⟨hnorm.of_norm, ?_⟩
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm) hw.le) 2).trans ?_
  exact le_of_tendsto' ((tendsto_const_nhds.mul hnorm.hasSum).pow 2) bd

variable [CompleteSpace G]

lemma conv_fubini {κ : Type*} (σ : κ → κ → κ) (hσ' : ∀ m, Function.Injective (σ · m))
    (U V : κ → ℝ)
    (hU : Summable (fun m => U m ^ 2)) (hV : Summable (fun n => V n ^ 2)) :
    Summable (fun p : κ × κ => (U p.2 * V (σ p.1 p.2)) ^ 2) ∧
    (∑' k, ∑' m, (U m * V (σ k m)) ^ 2) ≤ (∑' m, U m ^ 2) * ∑' n, V n ^ 2 := by
  have hUV := hU.mul_of_nonneg hV (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  let r (p : κ × κ) := (p.2, σ p.1 p.2)
  have hr : Function.Injective r := by
    rintro ⟨k,m⟩ ⟨l,n⟩ h
    change (m, σ k m) = (n, σ l n) at h
    injection h with hmn h
    subst n
    rw [hσ' m h]
  let u k m := U m * V (σ k m)
  have hu : Summable (fun p : κ × κ => u p.1 p.2 ^ 2) := by
    simp only [u, mul_pow]
    exact hUV.comp_injective (i := r) hr
  refine ⟨hu, ?_⟩
  change (∑' k, ∑' m, u k m ^ 2) ≤ _
  rw [hU.tsum_mul_tsum hV hUV]
  -- compare product-indexed sums
  refine hu.tsum_prod.ge.trans ?_
  refine hu.tsum_le_tsum_of_inj r hr (fun _ _ => by positivity) (fun p => ?_) hUV
  simp [u, mul_pow, r]

lemma conv_bound
    (B : E →L[ℝ] F →L[ℝ] G)
    (hs : (Fintype.card ι : ℝ) / 2 < s) (ht : 0 ≤ t) (hts : t ≤ s)
    (σ : (ι → ℤ) → (ι → ℤ) → (ι → ℤ))
    (hσ : ∀ k, Function.Injective (σ k))
    (hσ' : ∀ m, Function.Injective (σ · m))
    (tri : ∀ k m, ‖k‖ ≤ ‖m‖ + ‖σ k m‖) :
    ∃ K : ℝ, ∀ (a : Modes ι E s) (b : Modes ι F t),
      ∃ c : Modes ι G t, (∀ k,
        HasSum (fun m => B (a.coef m) (b.coef (σ k m))) (c.coef k)) ∧
        ‖c‖ ≤ K * ‖a‖ * ‖b‖ := by
  let d := frequencyWeight (ι := ι) (-s)
  have hd : Summable (fun m => d m ^ 2) := by
    simp only [d, sq, ← frequencyWeight_add]
    exact summable_frequencyWeight (by linarith)
  let C := (2:ℝ) ^ t * ‖B‖
  let K := C^2 * (4 * (∑' m, d m ^ 2))
  have hK : 0 ≤ K := by
    unfold K
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (tsum_nonneg fun _ => sq_nonneg _))
  refine ⟨√K, ?_⟩
  intro a b
  let U m := frequencyWeight s m * ‖a.coef m‖
  let V n := frequencyWeight t n * ‖b.coef n‖
  have hU : Summable (fun m => U m ^ 2) := a.mem
  have hV : Summable (fun n => V n ^ 2) := b.mem
  let u k m := U m * V (σ k m)
  obtain ⟨hu,hu'⟩ := conv_fubini σ hσ' U V hU hV
  rw [← norm_sq a, ← norm_sq b] at hu'
  let f k m := B (a.coef m) (b.coef (σ k m))
  let c k := ∑' m, f k m
  have bd k : Summable (f k) ∧
      (frequencyWeight t k * ‖c k‖) ^ 2 ≤ K * ∑' m, u k m ^ 2 := by
    apply conv_cs (f k) d (u k) hd (hu.prod_factor k) (hσ k) (frequencyWeight_pos t k)
    intro m
    refine (mul_le_mul_of_nonneg_left (B.le_opNorm₂ _ _) (frequencyWeight_pos _ _).le).trans ?_
    refine (mul_le_mul_of_nonneg_right (frequencyWeight_conv (tri k m) ht hts) (by positivity)).trans ?_
    unfold C d u U V
    apply le_of_eq
    ring
  have hmajor := hu.prod.mul_left K
  have hc := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => (bd k).2) hmajor
  refine ⟨⟨c, hc⟩, fun k => (bd k).1.hasSum, ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq, mul_pow, mul_pow, Real.sq_sqrt hK, mul_assoc]
  refine (hc.tsum_le_tsum (fun k => (bd k).2) hmajor).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hu' hK

lemma conv_exists
    (B : E →L[ℝ] F →L[ℝ] G)
    (hs : (Fintype.card ι : ℝ) / 2 < s) (ht : 0 ≤ t) (hts : t ≤ s)
    (σ : (ι → ℤ) → (ι → ℤ) → (ι → ℤ))
    (hσ : ∀ k, Function.Injective (σ k))
    (hσ' : ∀ m, Function.Injective (σ · m))
    (tri : ∀ k m, ‖k‖ ≤ ‖m‖ + ‖σ k m‖) :
    ∃ L : Modes ι E s →L[ℝ] Modes ι F t →L[ℝ] Modes ι G t,
      ∀ a b k, HasSum (fun m => B (a.coef m) (b.coef (σ k m))) ((L a b).coef k) := by
  obtain ⟨K,h⟩ := conv_bound B hs ht hts σ hσ hσ' tri
  choose c hc bd using h
  have h₁ a a' b : c (a+a') b = c a b + c a' b := by
    ext k
    apply (hc (a+a') b k).unique
    simpa using (hc a b k).add (hc a' b k)
  have h₂ (r : ℝ) a b : c (r • a) b = r • c a b := by
    ext k
    apply (hc (r • a) b k).unique
    simpa using (hc a b k).const_smul r
  have h₃ a b b' : c a (b+b') = c a b + c a b' := by
    ext k
    apply (hc a (b+b') k).unique
    simpa using (hc a b k).add (hc a b' k)
  have h₄ (r : ℝ) a b : c a (r • b) = r • c a b := by
    ext k
    apply (hc a (r • b) k).unique
    simpa using (hc a b k).const_smul r
  let L := LinearMap.mk₂ ℝ c h₁ h₂ h₃ h₄
  exact ⟨L.mkContinuous₂ K bd, hc⟩

lemma bilin_exists
    (B : E →L[ℝ] F →L[ℝ] G)
    (hs : (Fintype.card ι : ℝ) / 2 < s) (ht : 0 ≤ t) (hts : t ≤ s) :
    ∃ L : Modes ι E s →L[ℝ] Modes ι F t →L[ℝ] Modes ι G t,
      ∀ a b k, HasSum (fun m => B (a.coef m)
        ((2⁻¹:ℝ) • (b.coef (k-m) + b.coef (m-k) + b.coef (k+m) - b.coef (-(k+m)))))
        ((L a b).coef k) := by
  have sub (k m : ι → ℤ) : ‖k‖ ≤ ‖m‖ + ‖k-m‖ := by
    simpa using norm_add_le m (k-m)
  have add (k m : ι → ℤ) : ‖k‖ ≤ ‖m‖ + ‖k+m‖ := by simpa using sub k (-m)
  obtain ⟨L1,h1⟩ := conv_exists B hs ht hts (fun k m => k-m)
    (fun _ => sub_right_injective) (fun _ => sub_left_injective) sub
  obtain ⟨L2,h2⟩ := conv_exists B hs ht hts (fun k m => m-k)
    (fun _ => sub_left_injective) (fun _ => sub_right_injective)
    (fun k m => by rw [norm_sub_rev]; exact sub _ _)
  obtain ⟨L3,h3⟩ := conv_exists B hs ht hts (fun k m => k+m)
    add_right_injective add_left_injective add
  obtain ⟨L4,h4⟩ := conv_exists B hs ht hts (fun k m => -(k+m))
    (fun k => neg_injective.comp (add_right_injective k))
    (fun m => neg_injective.comp (add_left_injective m))
    (fun k m => by rw [norm_neg]; exact add _ _)
  refine ⟨(2⁻¹:ℝ) • (L1 + L2 + L3 - L4), fun a b k => ?_⟩
  have h := (((h1 a b k).add (h2 a b k)).add (h3 a b k)).sub (h4 a b k)
  simpa using h.const_smul (2⁻¹:ℝ)

public section

/-- Sobolev product induced by a bounded bilinear map. -/
def bilin (B : E →L[ℝ] F →L[ℝ] G)
    (hs : (Fintype.card ι : ℝ) / 2 < s) (ht : 0 ≤ t) (hts : t ≤ s) :
    Modes ι E s →L[ℝ] Modes ι F t →L[ℝ] Modes ι G t :=
  (bilin_exists B hs ht hts).choose

lemma hasSum_bilin
    (B : E →L[ℝ] F →L[ℝ] G)
    (hs : (Fintype.card ι : ℝ) / 2 < s) (ht : 0 ≤ t) (hts : t ≤ s)
    (a : Modes ι E s) (b : Modes ι F t) (k : ι → ℤ) :
    HasSum (fun m => B (a.coef m)
      ((2⁻¹:ℝ) • (b.coef (k-m) + b.coef (m-k) + b.coef (k+m) - b.coef (-(k+m)))))
      ((bilin B hs ht hts a b).coef k) :=
  (bilin_exists B hs ht hts).choose_spec a b k

end

end Yamabe.Sobolev.Modes

end
end OAI

namespace OAI

/-!
# Flat Sobolev products

`Modes.bilin` represents pointwise bilinear products. This also works
when the right argument has order below the embedding threshold but a
continuous representative is given.
-/

public section
noncomputable section

open MeasureTheory
namespace Yamabe.Sobolev

variable {ι E F G : Type*} [Fintype ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {f : UnitAddTorus ι → E} {g : UnitAddTorus ι → F}

lemma hartleyCoefficient_cas_smul (hg : Continuous g) (k m : ι → ℤ) :
    hartleyCoefficient (fun x => cas k x • g x) m =
      (2⁻¹:ℝ) • (hartleyCoefficient g (k-m) + hartleyCoefficient g (m-k) + hartleyCoefficient g (k+m) - hartleyCoefficient g (-(k+m))) := by
  unfold hartleyCoefficient
  simp_rw [smul_smul, mul_comm (cas m _), cas_mul_cas k m,
           div_eq_inv_mul, mul_smul, sub_smul, add_smul]
  rw [integral_smul, integral_sub, integral_add, integral_add]
  all_goals exact integrable_torus (by fun_prop)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]

lemma parseval_bilinear_vector [CompleteSpace F]
    (B : E →L[ℝ] F →L[ℝ] G)
    (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun n => B (hartleyCoefficient f n) (hartleyCoefficient g n)) (∫ x, B (f x) (g x)) := by
  have h (p : G →L[ℝ] ℝ) :
      HasSum (fun n => p (B (hartleyCoefficient f n) (hartleyCoefficient g n))) (p (∫ x, B (f x) (g x))) := by
    rw [← p.integral_comp_comm (integrable_torus (by fun_prop))]
    exact parseval_bilinear ((ContinuousLinearMap.compL ℝ F G ℝ p).comp B) hf hg
  let e := (Module.finBasis ℝ G).equivFun.toContinuousLinearEquiv
  rw [← e.symm_apply_apply (∫ x, B (f x) (g x)), ← e.hasSum]
  exact Pi.hasSum.mpr fun i => h ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)

lemma hasSum_hartleyCoefficient_bilin [CompleteSpace F]
    (B : E →L[ℝ] F →L[ℝ] G)
    (hf : Continuous f) (hg : Continuous g) (k : ι → ℤ) :
    HasSum (fun m => B (hartleyCoefficient f m)
      ((2⁻¹:ℝ) • (hartleyCoefficient g (k-m) + hartleyCoefficient g (m-k) + hartleyCoefficient g (k+m) - hartleyCoefficient g (-(k+m)))))
      (hartleyCoefficient (fun x => B (f x) (g x)) k) := by
  have hg' : Continuous (fun x => cas k x • g x) := by fun_prop
  simpa only [hartleyCoefficient_cas_smul hg, map_smul] using! parseval_bilinear_vector B hf hg'

namespace Modes

variable {s t : ℝ}

lemma coef_bilin [CompleteSpace F]
    (B : E →L[ℝ] F →L[ℝ] G)
    (hs : (Fintype.card ι : ℝ) / 2 < s) (ht : 0 ≤ t) (hts : t ≤ s)
    {a : Modes ι E s} {b : Modes ι F t}
    (hf : Continuous f) (hg : Continuous g) (ha : a.coef = hartleyCoefficient f) (hb : b.coef = hartleyCoefficient g) :
    (bilin B hs ht hts a b).coef = hartleyCoefficient (fun x => B (f x) (g x)) := by
  funext k
  have h := hasSum_bilin B hs ht hts a b k
  rw [ha, hb] at h
  exact h.unique (hasSum_hartleyCoefficient_bilin B hf hg k)

lemma eval_bilin [FiniteDimensional ℝ F]
    (B : E →L[ℝ] F →L[ℝ] G)
    (hs : (Fintype.card ι : ℝ) / 2 < s) (ht : 0 ≤ t) (hts : t ≤ s)
    (a : Modes ι E s) (b : Modes ι F t)
    (ht' : (Fintype.card ι : ℝ) / 2 < t) (x : UnitAddTorus ι) :
    (bilin B hs ht hts a b).eval x = B (a.eval x) (b.eval x) := by
  have hf := a.continuous_eval hs
  have hg := b.continuous_eval ht'
  exact congrFun (eval_eq ht' (by fun_prop)
    (coef_bilin B hs ht hts hf hg (a.hartleyCoefficient_eval hs).symm (b.hartleyCoefficient_eval ht').symm)) x

end Modes
end Yamabe.Sobolev

end

end

end OAI
