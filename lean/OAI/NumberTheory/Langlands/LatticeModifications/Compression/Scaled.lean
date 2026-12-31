module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Accuracy
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Grids
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.MarkBasic

/-!
# Scaled coordinates and rounding

Distance to identity in sup norm in scaled coordinates. The determinant
change is controlled by volumes. Finally we can move a lattice to a grid by
rounding a basis.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open MeasureTheory

variable {ι : Type} {σ g : V ι}

section Scaled

variable (σ : V ι)

lemma scaled_eq_symm (h : Vpos σ) : scaled σ = (stretch h).symm := rfl

lemma scaled_apply (x : V ι) (i : ι) : scaled σ x i = x i / σ i := rfl

@[simp] lemma scaled_zero : scaled σ 0 = 0 := funext fun _ => zero_div _

@[simp] lemma scaled_add (x y : V ι) : scaled σ (x+y) = scaled σ x + scaled σ y :=
  funext fun _ => add_div ..

@[simp] lemma scaled_sub (x y : V ι) : scaled σ (x-y) = scaled σ x - scaled σ y :=
  funext fun _ => sub_div ..

@[simp] lemma scaled_smul (a : ℝ) (x : V ι) : scaled σ (a • x) = a • scaled σ x :=
  funext fun _ => mul_div_assoc ..

@[simp] lemma scaled_neg (x : V ι) : scaled σ (-x) = -scaled σ x :=
  funext fun _ => neg_div ..

@[simp] lemma scaled_one_apply (x : V ι) : scaled 1 x = x := funext fun _ => div_one _

end Scaled

variable [Fintype ι] {c ε : ℝ}

omit [Fintype ι] in
lemma scaled_inj (h : Vpos σ) : Function.Injective (scaled σ) :=
  (stretch h).symm.injective

lemma scaled_abs_le (σ x : V ι) (i : ι) :
    |x i / σ i| ≤ ‖scaled σ x‖ :=
  norm_le_pi_norm (scaled σ x) i

lemma scaled_le (h : Vpos σ) (hc : 0 ≤ c) {x} (hx : ∀ i, |x i| ≤ c * σ i) :
    ‖scaled σ x‖ ≤ c := by
  rw [pi_norm_le_iff_of_nonneg hc]
  intro i
  rw [Real.norm_eq_abs, scaled_apply, abs_div, abs_of_pos (h i)]
  exact (div_le_iff₀ (h i)).mpr (hx i)

lemma inside.scaled_le (h : Vpos σ) (hc : 0 ≤ c) (hg : ∀ i, g i ≤ c * σ i)
    {x} (hx : inside g x) : ‖scaled σ x‖ ≤ c :=
  Compression.scaled_le h hc fun i => (abs_of_nonneg (hx i).1).trans_le ((hx i).2.le.trans (hg i))

lemma snapV_close (h : Vpos σ) (hg : Vpos g) (hc : 0 ≤ c) (hs : ∀ i, g i ≤ c * σ i)
    (x : V ι) : ‖scaled σ (snapV g x - x)‖ ≤ c := by
  rw [← neg_sub x, scaled_neg, norm_neg]
  exact (sub_snapV hg x).scaled_le h hc hs

lemma scaled_const {t : ℝ} (ht : 0 < t) (x : V ι) :
    ‖scaled (fun _ => t) x‖ = ‖x‖ / t := by
  have : scaled (fun _ => t) x = t⁻¹ • x := funext fun _ => div_eq_inv_mul ..
  rw [this, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, div_eq_inv_mul]

namespace NearId

variable {f : V ι → V ι} {L L' : V ι ≃ₗ[ℝ] V ι}

lemma mono (hf : NearId σ f ε) (h : ε ≤ c) : NearId σ f c :=
  fun _ => (hf _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

lemma refl (σ : V ι) (h : 0 ≤ ε) :
    NearId σ (LinearEquiv.refl ℝ (V ι)) ε := by
  intro x
  simpa using mul_nonneg h (norm_nonneg (scaled σ x))

lemma upper (hf : NearId σ f ε) (x) :
    ‖scaled σ (f x)‖ ≤ (1+ε) * ‖scaled σ x‖ := by
  have := hf x
  rw [scaled_sub] at this
  linarith [norm_sub_norm_le (scaled σ (f x)) (scaled σ x)]

lemma lower (hf : NearId σ f ε) (x) :
    (1-ε) * ‖scaled σ x‖ ≤ ‖scaled σ (f x)‖ := by
  have := hf x
  rw [scaled_sub, norm_sub_rev] at this
  linarith [norm_sub_norm_le (scaled σ x) (scaled σ (f x))]

lemma injective {f : V ι →ₗ[ℝ] V ι} (hf : NearId σ f ε) (h : Vpos σ) (hε : ε < 1) :
    Function.Injective f := by
  intro x y he
  have := hf.lower (x-y)
  rw [map_sub, he, sub_self, scaled_zero, norm_zero] at this
  rw [scaled_sub, ← mul_zero (1-ε), mul_le_mul_iff_right₀ (sub_pos.mpr hε), norm_le_zero_iff,
    sub_eq_zero] at this
  exact scaled_inj h this

lemma trans (hf : NearId σ L ε) (hg : NearId σ L' c) (hc : 0 ≤ c) :
    NearId σ (L.trans L') (ε + c*(1+ε)) := by
  intro x
  rw [LinearEquiv.trans_apply, ← sub_add_sub_cancel (L' (L x)) (L x) x, scaled_add]
  refine (norm_add_le _ _).trans ?_
  linarith [hg (L x), hf x, mul_le_mul_of_nonneg_left (hf.upper x) hc]

lemma symm' (hf : NearId σ L ε) (hc : 0 ≤ c) (hc' : ε ≤ c * (1-ε)) :
    NearId σ L.symm c := by
  intro x
  obtain ⟨x,rfl⟩ := L.surjective x
  rw [LinearEquiv.symm_apply_apply, ← neg_sub (L x), scaled_neg, norm_neg]
  exact (hf x).trans (by
    apply le_trans (mul_le_mul_of_nonneg_right hc' (norm_nonneg _))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.lower x) hc)

lemma symm (hf : NearId σ L ε) (h : 0 ≤ ε) (hε : ε ≤ 1/2) :
    NearId σ L.symm (2*ε) := hf.symm' (by positivity) (by nlinarith)

private lemma det_bound_aux (hc : 0 ≤ c) (hL : ∀ x, ‖L x‖ ≤ c * ‖x‖) :
    |(L.det : ℝ)| ≤ c ^ Fintype.card ι := by
  have hsubset : (L.toLinearMap '' Metric.ball 0 1) ⊆ Metric.closedBall 0 c := by
    rintro _ ⟨x,hx,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hL x).trans (mul_le_of_le_one_right hc (le_of_lt (by simpa using hx)))

  have hm := measure_mono (μ := volume) hsubset
  have hp : 0 < volume (Metric.ball (0 : V ι) 1) :=
    Metric.isOpen_ball.measure_pos _ ⟨0,by simp⟩
  rw [Measure.addHaar_image_linearMap, Measure.addHaar_closedBall _ _ hc,
    ENNReal.mul_le_mul_iff_left hp.ne' measure_ball_lt_top.ne,
    ENNReal.ofReal_le_ofReal_iff (by positivity), Module.finrank_fintype_fun_eq_card] at hm
  rwa [LinearEquiv.coe_det]

lemma det_bound (hf : NearId σ L ε) (h : Vpos σ) (hε : 0 ≤ ε) :
    |(L.det : ℝ)| ≤ (1+ε) ^ Fintype.card ι := by
  let S := stretch h
  let P := (S.trans L).trans S.symm
  have : P.det = L.det := by
    simp [P, LinearEquiv.det_trans, LinearEquiv.det_symm, mul_comm]
  rw [← this]
  refine det_bound_aux (by positivity) fun x => ?_
  have := hf.upper (S x)
  rw [scaled_eq_symm σ h, LinearEquiv.symm_apply_apply] at this
  exact this

lemma log_det_le (hf : NearId σ L ε) (h : Vpos σ) (hε : 0 ≤ ε) :
    Real.log |(L.det : ℝ)| ≤ Nat.card ι * ε := by
  refine (Real.log_le_log (abs_pos.mpr L.det.ne_zero) (hf.det_bound h hε)).trans ?_
  rw [Real.log_pow, Nat.card_eq_fintype_card]
  exact mul_le_mul_of_nonneg_left
    (by simpa using Real.log_le_sub_one_of_pos (show 0 < 1+ε by positivity))
    (by positivity)

lemma log_det_abs (hf : NearId σ L ε) (h : Vpos σ) (hε : 0 ≤ ε) (he : ε ≤ 1/2) :
    |Real.log (abs (L.det : ℝ))| ≤ Nat.card ι * (2*ε) := by
  refine abs_le.mpr ⟨?_, (hf.mono (by linarith : ε ≤ 2*ε)).log_det_le h (by positivity)⟩
  have := (hf.symm hε he).log_det_le h (by positivity)
  rw [LinearEquiv.det_symm, map_inv, Units.val_inv_eq_inv_val, abs_inv, Real.log_inv] at this
  linarith

end NearId

variable {B : Type} [AddCommGroup B]

lemma IsML.wide (J : ML ι B) [IsML J] (h : Vpos σ) : ∃ c > 0, Wide J σ c := by
  obtain ⟨P,hP⟩ := IsML.exists_basis J
  let f := ((stretch h).trans P.symm).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨‖f‖+1, by positivity, P, hP, fun x => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have he : f (scaled σ (P x)) = x := by
    change P.symm (stretch h ((stretch h).symm _)) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  simpa only [he] using f.le_opNorm (scaled σ (P x))


lemma Wide.round_grid {J : ML ι B} (hw : Wide J σ c) (h : Vpos σ)
    (hg : Vpos g) {d : ℝ} (hd : 0 ≤ d) (hs : ∀ i, g i ≤ d * σ i)
    (he : Nat.card ι * d * c ≤ ε) (hε : ε < 1) :
    ∃ L : V ι ≃ₗ[ℝ] V ι, NearId σ L ε ∧ J.push L (.refl _) ≤ grid g B := by
  obtain ⟨P,hP,hwide⟩ := hw
  let b := Pi.basisFun ℝ ι
  let Q := b.constr ℝ fun i => snapV g (P (b i))
  have eq (x) : Q x = ∑ i, x i • snapV g (P (b i)) := by
    simp [Q, Module.Basis.constr_apply_fintype, b]
  let f := Q.comp P.symm.toLinearMap
  have near : NearId σ f ε := by
    intro y
    obtain ⟨x,rfl⟩ := P.surjective y
    have eq' : f (P x) - P x = ∑ i, x i • (snapV g (P (b i)) - P (b i)) := by
      change Q (P.symm (P x)) - _ = _
      rw [LinearEquiv.symm_apply_apply, eq]
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← map_smul P, ← map_sum P]
      rw [show ∑ i, x i • b i = x by simpa [b] using b.sum_repr x]
    rw [eq', scaled_eq_symm σ h, map_sum]

    calc
      _ ≤ ∑ _i : ι, ‖x‖ * d := (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => by
        rw [map_smul, norm_smul]
        exact mul_le_mul (norm_le_pi_norm x i) (snapV_close h hg hd hs _)
          (norm_nonneg _) (norm_nonneg _))
      _ = Nat.card ι * d * ‖x‖ := by
        rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]
        ring
      _ ≤ Nat.card ι * d * (c * ‖scaled σ (P x)‖) :=
        mul_le_mul_of_nonneg_left (hwide x) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
  have hin := near.injective h hε
  refine ⟨LinearEquiv.ofBijective f ⟨hin, LinearMap.surjective_of_injective hin⟩, near, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  apply mem_grid_iff.mpr
  change Q (P.symm x.1) ∈ net g
  rw [eq]
  refine (net g).sum_mem fun i _ => ?_
  obtain ⟨z,hz⟩ := (hP (P.symm x.1)).mp (by simpa using ML.fst_mem_proj hx) i
  rw [← hz, Int.cast_smul_eq_zsmul]
  exact (net g).zsmul_mem (snapV_mem _ _) _

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
