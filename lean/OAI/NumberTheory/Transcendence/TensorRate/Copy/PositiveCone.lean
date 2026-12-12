module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.SignedAverages
public import OAI.NumberTheory.Transcendence.TensorRate.Copy.CostReduction

/-!
# Cone of simultaneous tests

An inequality (on flat systems) passes if it corresponds to a
noisy preparation of a shared-label target at all scales.
Passes form a cone (tensoring). Barrier ensures consistency.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy

open Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open MeasureTheory Finset
open scoped Classical

variable {K E : Type} [RCLike K]

lemma pair_error {X Y : Type} [Fintype X] [Fintype Y]
    {x x' : X → K} {y y' : Y → K}
    {δ : ℝ} (hδ : δ ≤ 1)
    (hx : fro (x-x') ≤ δ * fro x) (hy : fro (y-y') ≤ δ * fro y) :
    fro (tmul x y - tmul x' y') ≤ (3 * δ) * fro (tmul x y) := by
  have hx' : fro x' ≤ 2 * fro x := by
    nth_rw 1 [← sub_sub_cancel x x']
    apply (fro_sub ..).trans
    nlinarith [fro_nonneg x]
  have e : tmul x y - tmul x' y' =
      tmul x' (y-y') - tmul (x'-x) y := by funext; simp; ring
  rw [e]
  apply (fro_sub ..).trans
  simp only [fro_prod]
  rw [show fro (x'-x) = fro (x-x') by simp [fro_norm,norm_sub_rev]]
  apply (add_le_add (mul_le_mul hx' hy (fro_nonneg _) (by linarith [fro_nonneg x]))
    (mul_le_mul_of_nonneg_right hx (fro_nonneg _))).trans
  exact le_of_eq (by ring)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E]

/-- Noise-scale certificate. -/
def TestPass (f : C(Spatial K E,ℝ)) : Prop :=
  ∃ s : Finset E, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ c : ℝ, ∀ t : ℝ, 0 ≤ t →
    ∃ b : Bundle E, b.On s ∧
    ∃ z : b.Index → K, fro (b.Y K - z) ≤ δ * fro (b.Y K) ∧
      ∀ p : Spatial K E, Fits p.1 (tensorObj b.layout z) (b.charge W + t * f p + c)

variable {f g : C(Spatial K E,ℝ)}

lemma TestPass.add (hf : TestPass f) (hg : TestPass g) : TestPass (f+g) := by
  obtain ⟨s,hf⟩ := hf
  obtain ⟨u,hg⟩ := hg
  refine ⟨s ∪ u, fun δ hδ hd => ?_⟩
  have hd' : δ / 3 ≤ 1 := by linarith
  obtain ⟨c,hc⟩ := hf _ (by positivity) hd'
  obtain ⟨d,hd₁⟩ := hg _ (by positivity) hd'
  refine ⟨c+d, fun t ht => ?_⟩
  obtain ⟨a,ha,x,hx,px⟩ := hc t ht
  obtain ⟨b,hb,y,hy,py⟩ := hd₁ t ht
  refine ⟨a.append b,(ha.mono subset_union_left).append (hb.mono subset_union_right),
    tmul x y ∘ a.split b, ?_, fun p => ?_⟩
  · rw [fro_equiv (a.split b) _ (tmul (a.Y K) (b.Y K) - tmul x y),
      fro_equiv (a.split b) _ _ (a.append_Y b)]
    · exact (pair_error hd' hx hy).trans_eq (by ring)
    · intro i; simp [a.append_Y b]
  · rw [Function.comp_def, tensorObj_equiv _ (a.split_local b) (y := tmul x y)
      (fun _ => rfl), tensorObj_prod, Bundle.append_charge, ContinuousMap.add_apply]
    exact ((px p).mul (py p)).mono (le_of_eq (by ring))

lemma TestPass.smul (hf : TestPass f) (r : ℝ) (hr : 0 ≤ r) : TestPass (r • f) := by
  obtain ⟨s,hf⟩ := hf
  refine ⟨s,fun δ hδ hd => ?_⟩
  obtain ⟨c,hc⟩ := hf δ hδ hd
  refine ⟨c,fun t ht => ?_⟩
  simpa [smul_eq_mul, mul_assoc] using hc (t*r) (mul_nonneg ht hr)

variable [BorelSpace E] [Patch]

lemma ideal (p : Spatial K E) (b : Bundle E) :
    p.1 (tensorObj b.layout (b.Y K)) = b.charge W := by
  rw [price_Y, show wid p.1 = W from funext p.wid_eq]

lemma TestPass.good (hf : ∀ p, 0 ≤ f p) : TestPass f := by
  let b := Bundle.single (fun _ : Unit => (0:E)) Unit
  refine ⟨_,fun δ hδ _ => ⟨0,fun t ht =>
    ⟨b,b.on_sites, b.Y K, ?_, fun p _ => ?_⟩⟩⟩
  · simpa [fro_norm] using mul_nonneg hδ.le (fro_nonneg (b.Y K))
  rw [ideal]
  exact (le_add_of_nonneg_right (mul_nonneg ht (hf p))).trans (add_zero _).ge

lemma TestPass.price {s} {b : Bundle E} (hs : b.On s)
    {x : b.Index → K} (hx : 0 < cosine x (b.Y K)) :
    TestPass (K := K) (E := E)
      ⟨fun p => p.1 (tensorObj b.layout x) + W s * Real.logb 2 ((cosine x (b.Y K)^2)⁻¹)
          - b.charge W, ((spatial_cont _).add continuous_const).sub continuous_const⟩ := by
  let f : C(Spatial K E,ℝ) :=
    ⟨fun p => p.1 (tensorObj b.layout x) + W s * Real.logb 2 ((cosine x (b.Y K)^2)⁻¹)
        - b.charge W, ((spatial_cont _).add continuous_const).sub continuous_const⟩
  change TestPass f
  refine ⟨s, fun δ hδ _ => ⟨W s * Real.logb 2 (δ⁻¹ ^ 2 + 1) + ‖f‖, fun t ht => ?_⟩⟩
  let n := ⌊t⌋₊
  let B (_ : Fin n) := b
  let a := Bundle.batch B
  let y : a.Index → K := tpow x n ∘ Bundle.unpack B
  have h : cosine y (a.Y K) = cosine x (b.Y K) ^ n := by
    rw [show a.Y K = tpow (b.Y K) n ∘ Bundle.unpack B from funext (Bundle.batch_Y B)]
    exact (cosine_equiv ..).trans (cosine_power ..)
  have ha : a.On s := Bundle.batch_on B (fun _ => hs)
  obtain ⟨z,hz,pz⟩ := sample ha (by rw [h]; exact pow_pos hx _) hδ
  refine ⟨a,ha,z,hz,fun p => (pz p.1).mono ?_⟩
  have e : tensorObj a.layout y = tensorObj b.layout x ^ n :=
    (tensorObj_equiv _ (Bundle.unpack_local B) (y := tpow x n) (fun _ => rfl)).trans
      (tensorObj_power b.layout x n)
  have w : a.charge W = n * b.charge W := by rw [Bundle.batch_charge]; simp [B]
  rw [p.wid_eq, h, pow_right_comm, ← inv_pow, Real.logb_pow, e, Price.pow, w]
  have d : (t - n) * -f p ≤ ‖f‖ :=
    (mul_le_mul_of_nonneg_left
      ((neg_le_abs (f p)).trans (f.norm_coe_le_norm p))
      (sub_nonneg.mpr (Nat.floor_le ht))).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le))
  simp only [f,ContinuousMap.coe_mk] at d ⊢
  linear_combination d

variable [Nonempty (Spatial K E)]

lemma residual {s} {b : Bundle E} (hs : b.On s)
    {z : b.Index → K} (hz : P (tensorObj b.layout z) ≤ b.charge W) :
    excess b (b.Y K - z) ≤ W s := by
  apply max_le (W_nonneg s)
  rw [sub_le_iff_le_add',sub_eq_add_neg]
  apply P_bound
  intro p
  let v (i : Bool) := if i then b.Y K else -z
  have pay : ∀ i, Fits p.1 (tensorObj b.layout (v i)) (b.charge W) := by
    rintro (_|_)
    · have zpay : Fits p.1 (tensorObj b.layout z) (b.charge W) :=
        fun _ => (le_P _ _).trans hz
      exact zpay.res (res_mask (f := id) (fun _ _ _ h => h) (b.layout.pure_const (-1))
        (fun _ => by simp [v]))
    · exact fun _ => (ideal p b).le
  have h := Fits.sum pay hs.supp
  simp [v,bits_bool,p.wid_eq] at h
  exact h.apply (add_nonneg (charge_nonneg _) (W_nonneg _))

open Filter

lemma TestPass.sound (hf : TestPass f) (sharp : Sharp K E) : ∃ p, 0 ≤ f p := by
  obtain ⟨q,-,hq⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.continuousOn
  refine ⟨q, ?_⟩
  by_contra! neg
  obtain ⟨s,h⟩ := hf
  obtain ⟨c,hc⟩ := h (1/10) (by norm_num) (by norm_num)
  let r := W s * entropy (1/2) 0
  have gt : Tendsto (fun t => t * f q + c) atTop atBot :=
    tendsto_atBot_add_const_right _ c (tendsto_id.atTop_mul_neg neg tendsto_const_nhds)
  obtain ⟨t,ht,cut,drop⟩ := ((eventually_ge_atTop 0).and ((gt.eventually (eventually_le_atBot 0)).and
    (gt.eventually (eventually_lt_atBot (- W s - 2*r))))).exists
  obtain ⟨b,hb,z,hz,pz⟩ := hc t ht
  obtain ⟨nz,fee⟩ := sharp.bound s b hb z (b.Y K - z) 0 (1/2) 0
    { add := by simp
      high := Or.inl ⟨rfl,rfl⟩
      pos := by norm_num
      low := by
        have rat := (div_le_iff₀ (fro_pos (b.Y_ne K))).mpr hz
        have hy := fro_nonneg (b.Y K)
        have he := fro_nonneg (b.Y K - z)
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),←Real.sqrt_eq_rpow]
        exact le_trans (b := 13/10) (by linarith only [rat])
          (Real.le_sqrt_of_sq_le (by norm_num)) }
  have p : P (tensorObj b.layout z) ≤ b.charge W + t * f q + c :=
    P_bound fun p => (pz p (tensorObj_ne.mpr nz)).trans
      (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hq (Set.mem_univ p)) ht)) le_rfl)
  have bp := p.trans (show _ ≤ b.charge W by linarith only [cut])
  linarith only [fee, p, drop, residual hb bp]

lemma accurate (sharp : Sharp K E) : Accurate K E P := by
  intro s b hs x hx
  obtain ⟨p,h⟩ := (TestPass.price hs hx).sound sharp
  simp only [ContinuousMap.coe_mk] at h
  exact (sub_nonneg.mp h).trans (add_le_add (le_P _ _) le_rfl)

end OAI.NumberTheory.Transcendence.TensorRate.Copy
