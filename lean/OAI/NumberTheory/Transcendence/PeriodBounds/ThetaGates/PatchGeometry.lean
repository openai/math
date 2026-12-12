module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ElementaryPatching
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LogarithmicBounds

/-!
# Seeds of surgery: geometry, shell and estimates

Separation and Gaussian estimates for the theta function cutting out
the seeds. Work directly with the theta bounds via distance to Z².
-/

@[expose] public section
noncomputable section

open Metric Set Filter
open scoped Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

/-! ## Geometry -/

lemma shell_zero (τ z) : shell τ z = 0 ↔ z ∈ seeds τ := by
  rw [shell,theta_zero]
  simp only [seeds,mem_range, div_eq_iff (by norm_num : (2:ℂ) ≠ 0), mul_comm z]
  exact exists_congr fun _ => eq_comm

lemma shell_period (τ) : Function.Periodic (shell τ) 1 := by
  intro z
  rw [shell, show 2 * (z+1) = 2*z + 1+1 by ring, theta_add_one, theta_add_one, neg_neg]
  rfl

lemma shell_entire (τ) : Differentiable ℂ (shell τ) :=
  (theta_holo τ).comp (by fun_prop : Differentiable ℂ (fun z : ℂ => 2 * z))

lemma shell_simple {τ z} (hz : z ∈ seeds τ) : deriv (shell τ) z ≠ 0 := by
  obtain ⟨d,ne,h⟩ := theta_deriv ((shell_zero ..).mpr hz)
  have a : HasDerivAt (shell τ) (d * (2 * 1)) z :=
    h.comp z ((hasDerivAt_id' z).const_mul 2)
  rw [a.deriv]
  exact mul_ne_zero ne (by norm_num)

lemma seeds_Z (τ v) : Z τ v ∈ seeds τ ↔ (2:ℝ) • v ∈ range inc := by
  rw [← shell_zero,shell, ← Z_double, ← not_iff_not]
  exact theta_ne_iff ..

lemma seeds_closed (τ) : IsClosed (seeds τ) :=
  (show seeds τ = {z | shell τ z = 0} by ext; exact (shell_zero ..).symm) ▸
    isClosed_eq (shell_entire τ).continuous continuous_const

lemma seeds_ne (τ) : (seeds τ).Nonempty := range_nonempty _

lemma seed_closed (τ a) : IsClosed (seed τ a) := (closed_grid (basis τ) _).isClosed_range

lemma seed_ne (τ a) : (seed τ a).Nonempty := range_nonempty _

lemma root_mem (τ a) : root τ a ∈ seed τ a :=
  ⟨0, by simp [inc_zero,Z_zero]⟩

lemma seed_sub (τ a) : seed τ a ⊆ seeds τ := by
  rintro _ ⟨v,rfl⟩
  dsimp only
  rw [root,← Z_add,seeds_Z]
  refine ⟨fun i => (a i).toNat + 2 * v i, ?_⟩
  ext i
  simp [inc]
  ring

lemma seed_unique {τ z a b} : z ∈ seed τ a → z ∈ seed τ b → a = b := by
  rintro ⟨u,rfl⟩ ⟨v,h⟩
  dsimp only at h
  rw [root,root,← Z_add,← Z_add] at h
  ext i
  have p := congrFun ((basis τ).injective h) i
  simp [inc] at p
  have : (a i).toNat + 2 * u i = (b i).toNat + 2 * v i := by
    rify
    linarith
  revert this
  cases a i <;> cases b i <;> simp <;> omega

lemma seeds_iff (τ z) : z ∈ seeds τ ↔ ∃ a, z ∈ seed τ a := by
  refine ⟨?_, fun ⟨a,h⟩ => seed_sub τ a h⟩
  obtain ⟨v,rfl⟩ : z ∈ range (Z τ) := (basis τ).surjective z
  rw [seeds_Z]
  rintro ⟨u,h⟩
  let a (i) := decide (u i % 2 = 1)
  refine ⟨a,fun i => u i / 2, ?_⟩
  dsimp only
  rw [root,← Z_add]
  refine congrArg _ (funext fun i => ?_)
  have e : ((a i).toNat:ℤ) + 2 * (u i / 2) = u i := by
    dsimp [a]
    by_cases p : u i % 2 = 1 <;> simp [p] <;> omega
  rify at e
  have x := congrFun h i
  simp [inc] at x ⊢
  linarith

lemma seed_labels (τ a z) : z ∈ seed τ a ↔ ∃ n, ∃ m : ℤ, z = stalk τ a n + m := by
  simp only [seed,mem_range,Z,inc,Complex.ofReal_intCast,stalk]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u true,u false, by ring⟩
  · rintro ⟨n,m,rfl⟩
    exact ⟨fun i => if i then n else m, by simp; ring⟩

lemma stalk_mem (τ a n) : stalk τ a n ∈ seed τ a :=
  (seed_labels ..).mpr ⟨n,0,by simp⟩

lemma Z_im (τ v) : (Z τ v).im = τ.im * v true := by simp [Z]

lemma stalk_im (τ a n) : (stalk τ a n).im = τ.im * ((a true).toNat/2 + n) := by
  simp [stalk,root,Z_im, mul_add]

lemma stalk_rep {τ a n n' m} (e : stalk τ a n = stalk τ a n' + (m:ℤ)) : n = n' := by
  simpa [stalk_im,τ.im_ne_zero] using congrArg Complex.im e

/-! ## Geometry on compacta -/

open Real ModularForm

/-- Tame shape and distortion constants. -/
structure Calm (τ : ℍ) (C : ℝ) : Prop extends Chop τ C where
  one : 1 ≤ C
  Z_le (v w) : dist (Z τ v) (Z τ w) ≤ C * dist v w
  le_Z (v w) : dist v w ≤ C * dist (Z τ v) (Z τ w)
  eta : |log ‖eta τ‖| ≤ C
  im : τ.im ≤ C
  ratio : 4 * (π / τ.im) ≤ C

lemma Chop.mono {τ C D} (h : Chop τ C) (le : C ≤ D) : Chop τ D where
  nonneg := h.nonneg.trans le
  lower v := (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg le)) (gap_nonneg _)).trans (h.lower v)
  upper v := (h.upper v).trans (exp_le_exp.mpr le)
  even v j := (h.even v j).trans (exp_le_exp.mpr le)

lemma calm {K} (hK : IsCompact K) : ∃ C, 1 ≤ C ∧ ∀ τ ∈ K, Calm τ C := by
  obtain ⟨A,_,hA⟩ := chop hK
  obtain ⟨B,hB,h⟩ := basis_bound hK
  have ct : Continuous (fun τ : ℍ => max |log ‖eta τ‖| (max τ.im (4 * (π / τ.im)))) :=
    (((cont_eta continuous_id').norm.log fun τ => norm_ne_zero_iff.mpr (eta_ne _)).abs).max
      (by fun_prop (disch := exact UpperHalfPlane.im_ne_zero))
  obtain ⟨D,d⟩ := (hK.image ct).bddAbove
  let C := max A (max B D)
  have ⟨a,b,t⟩ : A ≤ C ∧ B ≤ C ∧ D ≤ C := by simp [C]
  refine ⟨C,hB.trans b, fun τ hτ => ?_⟩
  obtain ⟨e,i,r⟩ := (max_le_iff.trans (and_congr_right fun _ => max_le_iff)).mp
    ((d (mem_image_of_mem _ hτ)).trans t)
  refine ⟨(hA τ hτ).mono a,hB.trans b, ?_, ?_,e,i,r⟩
  · intro v w
    rw [dist_eq_norm,← Z_sub,dist_eq_norm]
    exact (basis τ).toContinuousLinearMap.le_of_opNorm_le ((h τ hτ).1.trans b) _
  · intro v w
    rw [dist_eq_norm,dist_eq_norm,← Z_sub]
    nth_rw 1 [← (basis τ).symm_apply_apply (v-w)]
    exact (basis τ).symm.toContinuousLinearMap.le_of_opNorm_le ((h τ hτ).2.trans b) _

def halfGap (v : Plane ℝ) : ℝ := gap ((2:ℝ) • v) / 2

lemma halfGap_near (τ v) : IsLeast (range fun w : {w // Z τ w ∈ seeds τ} => dist v w.val) (halfGap v) := by
  have e := gap_scaled v 2 (by norm_num)
  constructor
  · obtain ⟨u,h⟩ := e.1
    refine ⟨⟨(2:ℝ)⁻¹ • inc u, ?_⟩, h⟩
    rw [seeds_Z, smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
    exact mem_range_self _
  · rintro _ ⟨⟨w,hw⟩,rfl⟩
    obtain ⟨u,hu⟩ := (seeds_Z ..).mp hw
    apply e.2
    exact ⟨u, by dsimp only; rw [hu, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]⟩

def pad (C : ℝ) := 1 / (4*C)

lemma pad_pos {C} (hc : 1 ≤ C) : 0 < pad C := by unfold pad; positivity
lemma pad_le {C} (hc : 1 ≤ C) : pad C ≤ 1 := one_div_le_one_div_of_le zero_lt_one
  (by linarith : 1 ≤ 4*C) |>.trans_eq (one_div_one)

namespace Calm

variable {τ : ℍ} {C : ℝ} (h : Calm τ C)
include h

lemma pos : 0 < C := zero_lt_one.trans_le h.one

lemma inf_le (v) : infDist (Z τ v) (seeds τ) ≤ C * halfGap v := by
  obtain ⟨⟨w,hw⟩,e⟩ := (halfGap_near τ v).1
  rw [← e]
  exact (infDist_le_dist_of_mem hw).trans (h.Z_le ..)

lemma le_inf (v) : halfGap v ≤ C * infDist (Z τ v) (seeds τ) := by
  obtain ⟨z,m,e⟩ := (seeds_closed τ).exists_infDist_eq_dist (seeds_ne _) (Z τ v)
  obtain ⟨w,rfl⟩ : z ∈ range (Z τ) := (basis τ).surjective z
  rw [e]
  exact le_trans ((halfGap_near τ v).2 (mem_range_self (⟨w,m⟩))) (h.le_Z ..)

lemma sep {z t} (hz : z ∈ seeds τ) (ht : t ∈ seeds τ) (ne : z ≠ t) :
    pad C + pad C ≤ dist z t := by
  obtain ⟨v,rfl⟩ : z ∈ range (Z τ) := (basis τ).surjective z
  obtain ⟨w,rfl⟩ : t ∈ range (Z τ) := (basis τ).surjective t
  obtain ⟨i,hi⟩ := (seeds_Z ..).mp hz
  obtain ⟨j,hj⟩ := (seeds_Z ..).mp ht
  have m := lattice_space (n := 2) (x := v-w) ⟨i-j,by rw [inc_sub,hi,hj,smul_sub]; norm_num⟩
    (sub_ne_zero.mpr (ne ∘ congrArg _))
  rw [← dist_eq_norm] at m
  have p := h.pos
  unfold pad
  field_simp
  push_cast at m
  linarith [h.le_Z v w]

lemma near {t z} (ht : t ∈ seeds τ) (hz : dist z t ≤ pad C) :
    infDist z (seeds τ) = dist z t := by
  obtain ⟨w,m,e⟩ := (seeds_closed τ).exists_infDist_eq_dist (seeds_ne _) z
  refine le_antisymm (infDist_le_dist_of_mem ht) ?_
  rw [e]
  rcases eq_or_ne t w with rfl|ne
  · exact le_rfl
  · linarith [h.sep ht m ne, dist_triangle t z w, dist_comm t z]

end Calm

def cloth (z : ℂ) := 1 + ‖z‖^2
lemma cloth_one (z) : 1 ≤ cloth z := le_add_of_nonneg_right (sq_nonneg _)
lemma cloth_pos (z) : 0 < cloth z := zero_lt_one.trans_le (cloth_one z)

lemma cloth_near {w z} (d : dist w z ≤ 2) : cloth w ≤ 9 * cloth z := by
  have m := pow_le_pow_left₀ (norm_nonneg w) (by
    rw [← dist_zero_right, ← dist_zero_right]
    linarith [dist_triangle w z 0] : ‖w‖ ≤ 2 + ‖z‖) 2
  unfold cloth
  nlinarith [sq_nonneg (‖z‖-2)]

lemma Calm.remedy {τ C} (h : Calm τ C) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (outside : ∀ z, pad C ≤ infDist z (seeds τ) → ‖f z‖ ≤ B * exp (A * cloth z))
    (z) : ‖f z‖ ≤ B * exp (9 * A * cloth z) := by
  have test w (gap : pad C ≤ infDist w (seeds τ)) (d : dist w z ≤ 2) :
      ‖f w‖ ≤ B * exp (9 * A * cloth z) := by
    apply (outside w gap).trans
    rw [mul_comm 9,mul_assoc]
    gcongr
    exact cloth_near d
  rcases le_or_gt (pad C) (infDist z (seeds τ)) with g|g
  · exact test z g (by simp)
  obtain ⟨t,m,e⟩ := (seeds_closed τ).exists_infDist_eq_dist (seeds_ne _) z
  rw [e] at g
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ⟨hf.differentiableOn,hf.continuous.continuousOn⟩ ?_ (subset_closure (mem_ball.mpr g))
  rw [frontier_ball _ (pad_pos h.one).ne']
  intro w d
  rw [mem_sphere] at d
  exact test w (by rw [h.near m d.le,d]) (by
    linarith [dist_triangle w t z, dist_comm z t,pad_le h.one])

/-! ## Estimates -/

lemma theta_norm (τ v) :
    ‖theta τ (Z τ v)‖ = ‖oddNorm τ v‖ * ‖eta τ‖ * exp (π / τ.im * (Z τ v).im^2) := by
  rw [oddNorm,norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (eta_ne _)),
    norm_mul,norm_e,mul_comm (exp _),mul_assoc,← exp_add,Z_im]
  have im : ((v true:ℂ) * Z τ v / 2).im = v true * (τ.im * v true) / 2 := by simp [Z_im]
  have := τ.im_pos
  rw [im, show -(2 * π * (v true * (τ.im * v true) / 2)) + π / τ.im * (τ.im * v true)^2 = 0 by
    field_simp; ring, exp_zero,mul_one]

namespace Calm

variable {τ : ℍ} {C : ℝ} (h : Calm τ C)
include h

lemma eta_low : exp (-C) ≤ ‖ModularForm.eta τ‖ :=
  (le_log_iff_exp_le (norm_pos_iff.mpr (eta_ne _))).mp (abs_le.mp h.eta).1

lemma eta_high : ‖ModularForm.eta τ‖ ≤ exp C :=
  (log_le_iff_le_exp (norm_pos_iff.mpr (eta_ne _))).mp (abs_le.mp h.eta).2

lemma fromInf (v) : infDist (Z τ v) (seeds τ) * exp (-C) ≤ halfGap v := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀' (exp_pos _)]
  exact (h.inf_le v).trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
    (div_nonneg (gap_nonneg _) (by norm_num)))

lemma both (z) (t) (ht : t = theta τ z ∨ t = shell τ z) :
    infDist z (seeds τ) * exp (-3*C + C⁻¹ * z.im^2) ≤ ‖t‖ ∧
    ‖t‖ ≤ exp (2*C*cloth z) := by
  have p := h.pos
  have a := τ.im_pos
  obtain ⟨w,v,eq,g,im,zm⟩ :
      ∃ w v, t = theta τ (Z τ w) ∧ halfGap v ≤ gap w ∧
        ((Z τ w).im^2 = z.im^2 ∨ (Z τ w).im^2 = 4 * z.im^2) ∧ Z τ v = z := by
    obtain ⟨v,rfl⟩ : z ∈ range (Z τ) := (basis τ).surjective z
    rcases ht with h|h
    · exact ⟨v,v,h,(Chop.through _).1, .inl rfl,rfl⟩
    · refine ⟨(2:ℝ) • v,v,by rw [h,shell,Z_double],(Chop.through _).2, .inr ?_, rfl⟩
      rw [Z_double]
      simp
      ring
  rw [eq,theta_norm]
  have g' := (h.fromInf v).trans g
  rw [zm] at g'
  have im2 := sq_nonneg z.im
  constructor
  · calc
      _ = exp (-C) * (infDist z (seeds τ) * exp (-C)) * exp (-C) * exp (C⁻¹ * z.im^2) := by
        rw [show -3*C = -C + -C + -C by ring]
        simp only [exp_add]
        ring
      _ ≤ _ := by
        have o := le_trans (mul_le_mul_of_nonneg_left g' (exp_pos (-C)).le) (h.lower w)
        have q : C⁻¹ ≤ π / τ.im := by
          rw [← one_div]
          gcongr
          · linarith [two_le_pi]
          · exact h.im
        have := h.eta_low
        gcongr ?_ * ?_ * exp (?_ * ?_)
        rcases im with i|i <;> linarith
  · have u : π / τ.im * (Z τ w).im^2 ≤ C * ‖z‖^2 :=
      calc
        _ ≤ π / τ.im * (4 * z.im^2) := by gcongr; rcases im with i|i <;> linarith
        _ = 4 * (π / τ.im) * z.im^2 := by ring
        _ ≤ _ := mul_le_mul h.ratio (sq_le_sq.mpr (by simpa using Complex.abs_im_le_norm z)) im2 p.le
    calc
      _ ≤ exp C * exp C * exp (C * ‖z‖^2) := by
        have := h.upper w
        have := h.eta_high
        gcongr
      _ ≤ _ := by
        rw [← exp_add,← exp_add,exp_le_exp,cloth]
        linarith [mul_nonneg p.le (sq_nonneg ‖z‖)]

lemma decay {t} (m : t ∈ seeds τ) :
    ‖deriv (shell τ) t‖⁻¹ ≤ exp (3*C) * exp (-C⁻¹ * t.im^2) := by
  have c : Continuous (fun z : ℂ => exp (-3*C + C⁻¹ * z.im^2)) := by fun_prop
  rw [← exp_add, ← inv_le_inv₀ (exp_pos _) (inv_pos.mpr (norm_pos_iff.mpr (shell_simple m))), inv_inv,
    ← exp_neg, show -(3*C + -C⁻¹*t.im^2) = -3*C + C⁻¹*t.im^2 by ring]
  refine le_of_tendsto_of_tendsto (c.continuousAt.mono_left nhdsWithin_le_nhds)
    ((shell_entire τ t).hasDerivAt.tendsto_slope.norm) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds t (pad_pos h.one))] with z ne d
  rw [slope_def_field,(shell_zero ..).mpr m,sub_zero,norm_div, ← dist_eq_norm,
    le_div_iff₀' (dist_pos.mpr (show z ≠ t from ne)), ← h.near m d]
  exact (h.both z _ (.inr rfl)).1

end Calm

/-! ## Price of approaching a seed -/

def strain (τ : ℍ) (z : ℂ) : ℝ := max 0 (log (infDist z (seeds τ))⁻¹)

lemma strain_nn (τ z) : 0 ≤ strain τ z := le_max_left ..

lemma load_eq (τ z) : load τ z = cloth z + strain τ z := rfl

lemma cloth_load (τ z) : cloth z ≤ load τ z := le_add_of_nonneg_right (strain_nn ..)

lemma load_one (τ z) : 1 ≤ load τ z := (cloth_one z).trans (cloth_load ..)
lemma load_pos (τ z) : 0 < load τ z := zero_lt_one.trans_le (load_one ..)

lemma inf_pos {τ z} : z ∉ seeds τ ↔ 0 < infDist z (seeds τ) :=
  (seeds_closed τ).notMem_iff_infDist_pos (seeds_ne _)

lemma inf_strain {τ z} (hz : z ∉ seeds τ) : exp (-strain τ z) ≤ infDist z (seeds τ) := by
  rw [← le_log_iff_exp_le (inf_pos.mp hz),strain,log_inv]
  exact neg_le.mp (le_max_right ..)

lemma strain_le {τ z x} (hx : 0 ≤ x) (d : exp (-x) ≤ infDist z (seeds τ)) :
    strain τ z ≤ x := by
  rw [strain,log_inv]
  exact max_le hx (neg_le.mp ((le_log_iff_exp_le ((exp_pos _).trans_le d)).mpr d))

namespace Calm
variable {τ : ℍ} {C : ℝ} (h : Calm τ C)
include h

lemma cost {z} (hz : z ∉ seeds τ) (t) (ht : t = theta τ z ∨ t = shell τ z) :
    t ≠ 0 ∧ |log ‖t‖| ≤ 3*C*load τ z := by
  obtain ⟨lo,hi⟩ := h.both _ _ ht
  have p := h.pos
  have low : exp (-(3*C*load τ z)) ≤ ‖t‖ := calc
    _ ≤ exp (-strain τ z) * exp (-3*C + C⁻¹ * z.im^2) := by
      rw [← exp_add,exp_le_exp,load_eq]
      nlinarith [h.one,strain_nn τ z,cloth_one z, show 0 ≤ C⁻¹ * z.im^2 by positivity]
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right (inf_strain hz) (exp_pos _).le) lo
  have ne := (exp_pos _).trans_le low
  refine ⟨norm_pos_iff.mp ne, abs_le.mpr ⟨(le_log_iff_exp_le ne).mpr low,
    ((log_le_iff_le_exp ne).mpr hi).trans ?_⟩⟩
  have := cloth_pos z
  gcongr
  · norm_num
  · exact cloth_load ..

lemma strain_halfGap {v x} (hx : 0 ≤ x) (g : exp (-x) ≤ halfGap v) :
    strain τ (Z τ v) ≤ C + x := by
  have p := h.pos
  refine strain_le (by positivity) ?_
  rw [show -(C+x) = -x - C by ring,exp_sub, div_le_iff₀' (exp_pos _)]
  apply (g.trans (h.le_inf v)).trans
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp C]) infDist_nonneg

lemma gap_strain {v} (hv : Z τ v ∉ seeds τ) :
    exp (-(C + strain τ (Z τ v))) ≤ halfGap v := by
  apply le_trans _ (h.fromInf v)
  rw [add_comm C,neg_add,exp_add]
  exact mul_le_mul_of_nonneg_right (inf_strain hv) (exp_pos _).le

end Calm

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
