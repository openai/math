module

public import OAI.NumberTheory.Transcendence.Arith.Thesis.LocalHaar
public import OAI.NumberTheory.Transcendence.Arith.Thesis.Psi
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Local Fourier inversion

At finite places, induct on test functions starting with the unit-ball indicator
and using dilation, translation and linearity. At infinity reduce to the real
inner-product-space Fourier transform.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.Place

variable {K : Type*} [Field K] [NumberField K]

open Metric Function

/-! ## Finite -/

section Finite

variable (w : FinPlace K)

local notation "F" => Completion (fin w)

lemma finite_induction {p : (F → ℂ) → Prop} {f} (hf : (fin w).Test f)
    (zero : p 0)
    (add : ∀ g h, p g → p h → p (g + h))
    (ballCase : ∀ (x : F) (a : Fˣ) (z : ℂ),
      p ((closedBall x ‖a.val‖).indicator (fun _ => z))) :
    p f := by
  have hc : IsCompact (tsupport f) := hf.2
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric hc hf.1.isOpen_fiber
    (fun x _ => mem_iUnion.mpr ⟨f x,rfl⟩)
  obtain ⟨a,ha,ha'⟩ := NormedField.exists_norm_lt F hδ
  let I := {s : Set F // ∃ x z, s = closedBall x ‖a‖ ∧ ∀ y ∈ s, f y = z}
  let U : I → Set F := Subtype.val
  have op (i : I) : IsOpen (U i) := by
    obtain ⟨_,x,z,rfl,-⟩ := i
    exact (IsUltrametricDist.isClopen_closedBall x ha.ne').isOpen
  have cover : tsupport f ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨z,hz⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨_, x, z, rfl, fun y hy => hz (closedBall_subset_ball ha' hy)⟩,
      mem_closedBall_self ha.le⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U op cover
  have disj : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    rintro ⟨_,x,z,rfl,_⟩ ⟨_,y,z',rfl,_⟩ ne
    exact (IsUltrametricDist.closedBall_eq_or_disjoint x y ‖a‖).resolve_left
      (fun he => ne (Subtype.ext he))
  have he : ∑ i ∈ t, (U i).indicator f = f := by
    funext y
    rw [Finset.sum_apply]
    by_cases hy : f y = 0
    · simp [indicator,hy]
    obtain ⟨i,hi,hiy⟩ := mem_iUnion₂.mp (ht (subset_tsupport f hy))
    rw [Finset.sum_eq_single_of_mem i hi, indicator_of_mem hiy]
    intro j _ hji
    exact indicator_of_notMem (fun hj => disjoint_left.mp (disj hji) hj hiy) _
  rw [← he]
  apply Finset.sum_induction _ p add zero
  rintro ⟨_,x,z,rfl,hz⟩ _
  change p ((closedBall x ‖a‖).indicator f)
  rw [indicator_congr hz]
  exact ballCase x (Units.mk0 a (norm_pos_iff.mp ha)) z

end Finite

section

variable {v : Place K} {f g : v.Completion → ℂ}

lemma Test.integrable_psi (hf : v.Test f) (x) :
    Integrable (fun y => f y * v.psi (-(x*y))) v.dx := by
  have hc := hf.continuous
  exact hf.integrable.mono (by fun_prop) (by simp)

lemma fourier_add (hf : v.Test f) (hg : v.Test g) :
    v.fourier (f+g) = v.fourier f + v.fourier g := by
  funext x
  simp only [fourier,Pi.add_apply,add_mul]
  exact integral_add (hf.integrable_psi x) (hg.integrable_psi x)

variable (v f)

lemma fourier_zero : v.fourier 0 = 0 := by ext; simp [fourier]

lemma fourier_apply_zero : v.fourier f 0 = ∫ y, f y ∂v.dx := by simp [fourier]

lemma fourier_mul (z : ℂ) :
    v.fourier (fun y => z * f y) = fun x => z * v.fourier f x := by
  funext x; simp only [fourier,mul_assoc,integral_const_mul]

lemma fourier_translate (b : v.Completion) :
    v.fourier (fun y => f (y-b)) = fun x => v.fourier f x * v.psi (-(x*b)) := by
  funext x
  unfold fourier
  rw [← integral_mul_const, ← integral_add_right_eq_self _ b]
  simp only [add_sub_cancel_right, mul_add, neg_add, AddChar.map_add_eq_mul, mul_assoc]

lemma fourier_modulate (b x : v.Completion) :
    v.fourier (fun y => f y * v.psi (-(y*b))) x = v.fourier f (b+x) := by
  simp only [fourier, add_mul, neg_add, AddChar.map_add_eq_mul, mul_assoc, mul_comm b]

lemma fourier_indicator (s t : Set v.Completion) (hs : MeasurableSet s)
    (h : ∀ b ∈ s, ∀ y, y-b ∈ s ↔ y ∈ s)
    (ht : ∀ x, x ∈ t ↔ ∀ y ∈ s, v.psi (x*y) = 1) (z : ℂ) :
    v.fourier (s.indicator (fun _ => z)) = t.indicator (fun _ => v.dx.real s * z) := by
  funext x
  by_cases hx : x ∈ t
  · rw [indicator_of_mem hx, fourier]
    have eq (y) :
        s.indicator (fun _ => z) y * v.psi (-(x*y)) = s.indicator (fun _ => z) y := by
      by_cases hy : y ∈ s
      · rw [AddChar.map_neg_eq_inv, (ht x).mp hx y hy, inv_one, mul_one]
      simp [hy]
    simp_rw [eq, integral_indicator hs, setIntegral_const, Complex.real_smul]
  rw [indicator_of_notMem hx]
  rw [ht] at hx
  push Not at hx
  obtain ⟨b,hb,hxb⟩ := hx
  have htr := congrFun (v.fourier_translate (s.indicator (fun _ => z)) b) x
  have eq : (fun y => s.indicator (fun _ => z) (y-b)) = s.indicator (fun _ => z) := by
    funext y
    simp only [indicator,h b hb]
  rw [eq, AddChar.map_neg_eq_inv] at htr
  by_contra hn
  exact hxb (by simpa using (mul_eq_left₀ hn).mp htr.symm)

end

section

variable (w : FinPlace K)
local notation "F" => Completion (fin w)

lemma dual_dual (x : F) :
    x ∈ closedBall (0:F) 1 ↔ ∀ y ∈ (fin w).dualBall, (fin w).psi (x*y) = 1 := by
  simp only [mem_closedBall,dist_zero_right]
  constructor
  · intro hx y hy
    rw [mul_comm]
    exact hy _ hx
  intro h
  obtain ⟨a,ha⟩ := exists_dual_radius w
  have hx : x * a.val ∈ (fin w).dualBall := by
    intro y hy
    rw [mul_assoc]
    apply h
    rw [ha,mem_closedBall,dist_zero_right,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hy
  rw [ha,mem_closedBall,dist_zero_right,norm_mul] at hx
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.mpr a.ne_zero)

private lemma stable (r : ℝ) (b : F) (hb : b ∈ closedBall (0:F) r) (y : F) :
    y-b ∈ closedBall (0:F) r ↔ y ∈ closedBall (0:F) r := by
  rw [mem_closedBall,dist_zero_right, IsUltrametricDist.closedBall_eq_of_mem hb,
    mem_closedBall,dist_eq_norm]

lemma basic_eq_closedBall :
    (fin w).basic = (closedBall (0:F) 1).indicator (fun _ => 1) := by
  funext x; simp [basic,indicator]

lemma fourier_basic_fin :
    (fin w).fourier (fin w).basic = (fin w).dualBall.indicator
      (fun _ => ((fin w).dx.real (closedBall 0 1) : ℂ)) := by
  rw [basic_eq_closedBall, fourier_indicator _ _ (fin w).dualBall measurableSet_closedBall
    (stable w 1), mul_one]
  intro x
  simp [dualBall]

lemma fourier_fourier_basic_fin :
    (fin w).fourier ((fin w).fourier (fin w).basic) = (fin w).basic := by
  rw [fourier_basic_fin, fourier_indicator _ _ _ (isCompact_dualBall w).measurableSet _
    (dual_dual w), basic_eq_closedBall, ← Complex.ofReal_mul,
    mul_comm, dx_dualBall, Complex.ofReal_one]
  obtain ⟨a,ha⟩ := exists_dual_radius w
  rw [ha]
  exact stable w _

lemma fourier_basic :
    ∀ᶠ v : Place K in cofinite, v.fourier v.basic = v.basic := by
  rw [eventually_iff_fin]
  filter_upwards [eventually_dualBall,eventually_dx] with w hw hv
  rw [fourier_basic_fin, basic_eq_closedBall, hw, measureReal_def, hv]
  simp

lemma basic_scaled (a : Fˣ) (x : F) :
    (fin w).basic (a.val⁻¹ * x) = if ‖x‖ ≤ ‖a.val‖ then 1 else 0 := by
  rw [basic,indicator]
  simp only [mem_ofPred, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr a.ne_zero), mul_one]

lemma exists_fourier_basic_scaled :
    ∃ (a : Fˣ) (z : ℂ), (fin w).fourier (fin w).basic =
      fun x => z * (fin w).basic (a.val * x) := by
  obtain ⟨a,ha⟩ := exists_dual_radius w
  refine ⟨a⁻¹, ((fin w).dx.real (closedBall 0 1) : ℂ), ?_⟩
  funext x
  rw [fourier_basic_fin, ha, Units.val_inv_eq_inv_val, basic_scaled]
  simp [indicator]

private structure Inverts (f : F → ℂ) : Prop where
  test : (fin w).Test f
  test_hat : (fin w).Test ((fin w).fourier f)
  inversion : ∀ x, (fin w).fourier ((fin w).fourier f) x = f (-x)

private lemma basic_inverts : Inverts w (fin w).basic where
  test := test_basic _
  test_hat := by
    obtain ⟨a,z,he⟩ := exists_fourier_basic_scaled w
    rw [he]
    exact ((test_basic w).dilate a).const_mul z
  inversion x := by rw [fourier_fourier_basic_fin]; simp [basic,indicator]

private lemma zero_inverts : Inverts w 0 where
  test := test_zero _
  test_hat := by rw [fourier_zero]; exact test_zero _
  inversion _ := by rw [fourier_zero,fourier_zero]; rfl

variable {w} {f g : (fin w).Completion → ℂ}

private lemma Inverts.add (hf : Inverts w f) (hg : Inverts w g) : Inverts w (f+g) where
  test := hf.test.add hg.test
  test_hat := by rw [fourier_add hf.test hg.test]; exact hf.test_hat.add hg.test_hat
  inversion x := by
    rw [fourier_add hf.test hg.test, fourier_add hf.test_hat hg.test_hat, Pi.add_apply,
      hf.inversion,hg.inversion]
    rfl

private lemma Inverts.const_mul (hf : Inverts w f) (z : ℂ) :
    Inverts w (fun y => z * f y) where
  test := hf.test.const_mul z
  test_hat := by rw [fourier_mul]; exact hf.test_hat.const_mul z
  inversion x := by simp only [fourier_mul, hf.inversion]

private lemma Inverts.translate (hf : Inverts w f) (b : F) :
    Inverts w (fun y => f (y-b)) where
  test := by
    let e := Homeomorph.subRight b
    have h := hf.test.1.comp_continuous e.continuous
    exact ⟨h,hf.test.2.comp_homeomorph e⟩
  test_hat := by
    rw [fourier_translate]
    let g (x : F) := (fin w).psi (-(x*b))
    have hc : Continuous (fun x : F => -(x*b)) := (continuous_id.mul continuous_const).neg
    have hg := (locallyConstant_psi_fin w).comp_continuous hc
    change IsLocallyConstant g at hg
    exact ⟨hf.test_hat.1.mul hg, hf.test_hat.2.mul_right (f' := g)⟩
  inversion x := by
    rw [fourier_translate, fourier_modulate, hf.inversion, neg_add_rev, ← sub_eq_add_neg]

private lemma Inverts.dilate (hf : Inverts w f) (a : Fˣ) :
    Inverts w (fun y => f (a.val * y)) := by
  have e := funext (fourier_dilate (fin w) f a)
  rw [← Units.val_inv_eq_inv_val] at e
  refine ⟨hf.test.dilate a, ?_, fun x => ?_⟩
  · rw [e]
    exact (hf.test_hat.dilate a⁻¹).const_mul _
  rw [e, fourier_mul]
  dsimp only
  rw [fourier_dilate, hf.inversion, Units.val_inv_eq_inv_val,
    inv_inv, map_inv₀, Complex.ofReal_inv, inv_inv, inv_mul_cancel_left₀, mul_neg]
  exact_mod_cast ((fin w).moduleCharacter_pos a).ne'

private lemma inverts_of_finite (hf : (fin w).Test f) : Inverts w f := by
  refine finite_induction w (p := Inverts w) hf (zero_inverts _) (fun _ _ => Inverts.add)
    (fun x a z => ?_)
  have he : (closedBall x ‖a.val‖).indicator (fun _ => z) =
      fun y => z * (fin w).basic ((a⁻¹).val * (y-x)) := by
    funext y
    rw [Units.val_inv_eq_inv_val,basic_scaled]
    simp [indicator,dist_eq_norm]
  rw [he]
  exact (((basic_inverts w).dilate a⁻¹).translate x).const_mul z

end

/-! ## Archimedean -/

open scoped FourierTransform SchwartzMap ComplexConjugate

namespace Infinity

private lemma mathlib_inversion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : 𝓢(E, ℂ)) (x : E) :
    𝓕 (𝓕 (f : E → ℂ)) x = f (-x) := by
  have h := congrArg (fun g : 𝓢(E, ℂ) => g (-x)) (FourierPair.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) f)
  simpa only [SchwartzMap.fourierInv_coe,SchwartzMap.fourier_coe,
    Real.fourierInv_eq_fourier_neg, neg_neg] using h

variable {w : InfinitePlace K}

lemma test_iff_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (inf w).Completion ≃L[ℝ] E) (f : (inf w).Completion → ℂ) :
    (inf w).Test f ↔ ∃ g : 𝓢(E, ℂ), f = (fun x => g (e x)) := by
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e.symm g, ?_⟩
    funext x
    change g x = g (e.symm (e x))
    rw [e.symm_apply_apply]
  · rintro ⟨g,rfl⟩
    exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e g, rfl⟩

lemma test_iff_real (hw : w.IsReal) (f : (inf w).Completion → ℂ) :
    (inf w).Test f ↔ ∃ g : 𝓢(ℝ, ℂ), f = (fun x => g (equivReal hw x)) :=
  test_iff_comp (equivReal hw).toLinearEquiv.toContinuousLinearEquiv _

lemma test_iff_complex (hw : w.IsComplex) (f : (inf w).Completion → ℂ) :
    (inf w).Test f ↔ ∃ g : 𝓢(ℂ, ℂ), f = (fun x => g (equivComplex hw x)) :=
  test_iff_comp (equivComplex hw).toLinearEquiv.toContinuousLinearEquiv _

lemma fourier_real (hw : w.IsReal) (f : ℝ → ℂ) :
    (inf w).fourier (fun x => f (equivReal hw x)) = fun x => 𝓕 f (equivReal hw x) := by
  funext x
  rw [fourier, integral_dx_real hw, Real.fourier_real_eq]
  congr 1
  funext y
  rw [AlgEquiv.apply_symm_apply, psi_inf_real hw, map_neg, map_mul,
    AlgEquiv.apply_symm_apply, mul_comm _ y, mul_comm (f y)]
  rfl

private lemma inversion_real (hw : w.IsReal) (f) (hf : (inf w).Test f) :
    (inf w).Test ((inf w).fourier f) ∧
    ∀ x, (inf w).fourier ((inf w).fourier f) x = f (-x) := by
  obtain ⟨g,rfl⟩ := (test_iff_real hw _).mp hf
  rw [fourier_real, fourier_real, test_iff_real hw]
  exact ⟨⟨𝓕 g,rfl⟩, fun x => by simpa using mathlib_inversion g (equivReal hw x)⟩

lemma psi_inf_complex (hw : w.IsComplex) (x) :
    (inf w).psi x = Thesis.phase (2 * (equivComplex hw x).re) := by
  rw [psi_inf]
  change Thesis.phase (((inf w).deg : ℝ) * (embedding w x).re) = _
  rw [degComplex hw, equivComplex_apply, Nat.cast_ofNat]

lemma fourier_complex (hw : w.IsComplex) (f : ℂ → ℂ) :
    (inf w).fourier (fun x => f (equivComplex hw x)) =
      fun x => 2 * 𝓕 f (conj (equivComplex hw (2 * x))) := by
  funext x
  rw [fourier, integral_dx_complex hw, Complex.real_smul, Complex.ofReal_ofNat, Real.fourier_eq]
  congr 2
  funext y
  have h : inner ℝ y (conj (equivComplex hw (2*x))) = 2 * (equivComplex hw x * y).re := by
    rw [Complex.inner, ← map_mul, Complex.conj_re, map_mul, map_ofNat, mul_assoc]
    simp only [two_mul,Complex.add_re]
  rw [h, psi_inf_complex hw, AlgEquiv.apply_symm_apply, map_neg, map_mul (equivComplex hw),
    AlgEquiv.apply_symm_apply, Complex.neg_re, mul_neg, mul_comm (f y)]
  rfl

private lemma complex_dual (hw : w.IsComplex) (f : 𝓢(ℂ, ℂ)) :
    let g (x : (inf w).Completion) := 2 * f (conj (equivComplex hw (2*x)))
    (inf w).Test g ∧ ∀ x, (inf w).fourier g x = 𝓕 f (equivComplex hw x) := by
  let a : (inf w).Completionˣ := Units.mk0 2 two_ne_zero
  let h : ℂ → ℂ := f ∘ Complex.conjLIE
  let k (y) := h (equivComplex hw y)
  have hk : (inf w).Test k := (test_iff_complex hw _).mpr
    ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      Complex.conjLIE.toContinuousLinearEquiv f, rfl⟩
  refine ⟨(hk.dilate a).const_mul 2, fun x => ?_⟩
  change (inf w).fourier (fun y => 2 * k (a.val*y)) x = _
  have hd : (inf w).moduleCharacter a = 4 := by
    rw [moduleComplex hw]
    change ‖equivComplex hw 2‖ ^ 2 = 4
    rw [map_ofNat]; norm_num
  have he : 2 * (a.val⁻¹ * x) = x := mul_inv_cancel_left₀ a.ne_zero _
  rw [fourier_mul]
  dsimp only
  rw [fourier_dilate, hd, fourier_complex hw h]
  dsimp only [h]
  rw [he, Real.fourier_comp_linearIsometry, Complex.conjLIE_apply, starRingEnd_self_apply,
    ← SchwartzMap.fourier_coe]
  push_cast
  ring

private lemma inversion_complex (hw : w.IsComplex) (f) (hf : (inf w).Test f) :
    (inf w).Test ((inf w).fourier f) ∧
    ∀ x, (inf w).fourier ((inf w).fourier f) x = f (-x) := by
  obtain ⟨g,rfl⟩ := (test_iff_complex hw _).mp hf
  obtain ⟨h,e⟩ := complex_dual hw (𝓕 g)
  rw [fourier_complex, ← SchwartzMap.fourier_coe]
  refine ⟨h, fun x => ?_⟩
  rw [e x, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    mathlib_inversion]
  simp only [map_neg]

end Infinity

variable {v : Place K} {f : v.Completion → ℂ}

lemma Test.inversion (hf : v.Test f) :
    v.Test (v.fourier f) ∧ ∀ x, v.fourier (v.fourier f) x = f (-x) := by
  cases v with
  | fin w =>
    exact ⟨(inverts_of_finite hf).test_hat,(inverts_of_finite hf).inversion⟩
  | inf w =>
    rcases w.isReal_or_isComplex with h|h
    · exact Infinity.inversion_real h _ hf
    · exact Infinity.inversion_complex h _ hf

lemma Test.fourier (hf : v.Test f) : v.Test (v.fourier f) := hf.inversion.1

lemma Test.fourier_fourier (hf : v.Test f) (x) :
    v.fourier (v.fourier f) x = f (-x) := hf.inversion.2 x

end OAI.NumberTheory.Transcendence.Arith.Place

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

variable {K : Type*} [Field K] [NumberField K] {f : Tests K}

lemma Test.hat (hf : Test f) : Test (hat f) where
  each v := (hf.each v).fourier
  basic := by
    filter_upwards [hf.basic, Place.fourier_basic] with v hv hb
    rw [Thesis.hat,hv,hb]

lemma tensor_hat_hat (hf : Test f) (x) :
    tensor (hat (hat f)) x = tensor f (-x) := by
  exact finprod_congr (fun v => (hf.each v).fourier_fourier (x v))

lemma tensor_hat_dilate (hf : Test f) (t : Idele K) (x) :
    tensor (hat (dilate f t)) x = (Idele.moduleCharacter t : ℂ)⁻¹ *
      tensor (hat f) (Idele.toAdele (t⁻¹) * x) := by
  unfold tensor
  rw [Idele.moduleCharacter_def]
  have ht := t.finite_moduleCharacter
  rw [show ((∏ᶠ v : Place K, v.moduleCharacter (t v) : ℝ) : ℂ) = _
        from map_finprod Complex.ofRealHom ht,
    ← finprod_inv_distrib, ← finprod_mul_distrib _ (hf.hat.finite _)]
  · refine finprod_congr fun v => ?_
    change _ = _ * v.fourier (f v) (((t v)⁻¹).val * x v)
    rw [Units.val_inv_eq_inv_val]
    exact v.fourier_dilate (f v) (t v) (x v)
  · exact (ht.fun_comp (map_one Complex.ofRealHom)).inv

end OAI.NumberTheory.Transcendence.Arith.Thesis
