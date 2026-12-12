module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The Laplacian and subharmonic maximum principle

Further Laplacian API (composition, bilinear, sum).
For C² functions with nonnegative Laplacian we prove the maximum principle, the
three-circles bound and a punctured disc maximum principle.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Lap

open Filter Topology InnerProductSpace Laplacian

variable {E : Type*} [NormedAddCommGroup E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {x : E}

lemma fderiv_fderiv_comp [NormedSpace ℝ E] {f : F → G} {g : E → F}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) x v w =
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x v w) +
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  have eq : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x] fun y => (fderiv ℝ f ∘ g) y ∘L fderiv ℝ g y := by
    filter_upwards [hg.continuousAt.eventually (hf.eventually (by simp)), hg.eventually (by simp)]
      with y hf hg using fderiv_comp y (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide))
  have hf₂ := (hf.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  have hg₂ := (hg.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  rw [eq.fderiv_eq, ((hf₂.hasFDerivAt.comp x (hg.differentiableAt (by decide)).hasFDerivAt).clm_comp
      hg₂.hasFDerivAt).fderiv]
  rfl

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

lemma coord (b : OrthonormalBasis ι ℝ E) (f : E → F) :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) := by
  simp [laplacian_eq_iteratedFDeriv_orthonormalBasis f b, iteratedFDeriv_two_apply]

lemma comp (b : OrthonormalBasis ι ℝ E) {f : F → G} {g : E → F}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) :
    Δ (f ∘ g) x = fderiv ℝ f (g x) (Δ g x) +
      ∑ i, fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x (b i)) (fderiv ℝ g x (b i)) := by
  simp only [coord b, fderiv_fderiv_comp hf hg, Finset.sum_add_distrib, map_sum]

lemma prodMk {f : E → F} {g : E → G} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y => (f y, g y)) x = (Δ f x, Δ g x) :=
  Prod.ext
    ((hf.prodMk hg).laplacian_CLM_comp_left (l := ContinuousLinearMap.fst ℝ F G)).symm
    ((hf.prodMk hg).laplacian_CLM_comp_left (l := ContinuousLinearMap.snd ℝ F G)).symm

lemma bilin (b : OrthonormalBasis ι ℝ E) (B : F →L[ℝ] G →L[ℝ] H)
    {f : E → F} {g : E → G} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y => B (f y) (g y)) x =
      B (f x) (Δ g x) + B (Δ f x) (g x) +
      (2 : ℝ) • ∑ i, B (fderiv ℝ f x (b i)) (fderiv ℝ g x (b i)) := by
  have hB := B.isBoundedBilinearMap
  have dB : fderiv ℝ (fun z : F × G => B z.1 z.2) = ⇑B.deriv₂ := by
    funext z
    rw [hB.fderiv]
    rfl
  refine (comp b hB.contDiff.contDiffAt (hf.prodMk hg)).trans ?_
  have dfg := ((hf.differentiableAt (by decide)).hasFDerivAt.prodMk
    (hg.differentiableAt (by decide)).hasFDerivAt).fderiv
  simp only [prodMk hf hg, dB, B.deriv₂.fderiv, dfg, ContinuousLinearMap.coe_deriv₂,
    ContinuousLinearMap.prod_apply, Finset.sum_add_distrib, two_smul]

lemma scalar_comp {f : ℝ → F} {g : E → ℝ}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) :
    Δ (f ∘ g) x = Δ g x • deriv f (g x) + ‖fderiv ℝ g x‖ ^ 2 • deriv (deriv f) (g x) := by
  let b := stdOrthonormalBasis ℝ E
  have := FiniteDimensional.complete ℝ E
  have d2 (y : ℝ) : fderiv ℝ (fderiv ℝ f) (g x) y y = y^2 • deriv (deriv f) (g x) := by
    simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, sq, iteratedDeriv_succ] using
      (iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod (f := f) (x := g x) (m := ![y,y]))
  have e : ∑ i, (fderiv ℝ g x (b i))^2 = ‖fderiv ℝ g x‖^2 := by
    simpa only [toDual_symm_apply, LinearIsometryEquiv.norm_map] using
      b.sum_sq_inner_left ((toDual ℝ E).symm (fderiv ℝ g x))
  rw [comp b hf hg, fderiv_eq_smul_deriv]
  simp_rw [d2, ← Finset.sum_smul, e]

lemma sum {α : Type*} {s : Finset α} {f : α → E → F} (h : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    Δ (fun x => ∑ i ∈ s, f i x) x = ∑ i ∈ s, Δ (f i) x := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_fun_sum_apply (n := 2) h, sum_apply]
  rw [Finset.sum_comm]

/-! ## Maximum principle -/

lemma deriv_deriv_nonpos {f : ℝ → ℝ} {a : ℝ} (h : IsLocalMax f a) (hc : ContinuousAt f a) :
    deriv (deriv f) a ≤ 0 := by
  by_contra! hp
  have lo := isLocalMin_of_deriv_deriv_pos hp h.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 a] fun _ => f a := by
    filter_upwards [h, lo] with y hy hy' using le_antisymm hy hy'
  simp [he.deriv.deriv_eq] at hp

lemma hessian_nonpos {f : G → ℝ} {x : G}
    (h : IsLocalMax f x) (hc : ContDiffAt ℝ 2 f x) (v : G) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  let g : ℝ → G := fun t => x + L t
  have gx : g 0 = x := by simp [g]
  rw [← gx] at h hc ⊢
  have hg : ContDiffAt ℝ 2 g 0 := by fun_prop
  have hn : iteratedDeriv 2 (f ∘ g) 0 ≤ 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact deriv_deriv_nonpos (h.comp_continuous hg.continuousAt) (hc.comp _ hg).continuousAt
  have dg : fderiv ℝ g = fun _ => L := by ext; simp [g]
  have Lv : L 1 = v := by simp [L]
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_two_apply, fderiv_fderiv_comp hc hg, dg, Lv] at hn
  simpa using hn

variable {f : E → ℝ}

lemma nonpos (h : IsLocalMax f x) (hc : ContDiffAt ℝ 2 f x) : Δ f x ≤ 0 := by
  rw [coord (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_nonpos fun _ _ => hessian_nonpos h hc _

lemma norm_sq (x : E) : Δ (fun y : E => ‖y‖ ^ 2) x = 2 * Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have hid : Δ (id : E → E) x = 0 := by simp [coord b, funext fun x : E => fderiv_id (𝕜 := ℝ) (x := x)]
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have BB (y) : B y y = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
  simpa [BB, hid, b.orthonormal.norm_eq_one] using
    bilin (x := x) b B contDiffAt_id contDiffAt_id

/-- C² at the point and Laplacian nonnegative there. -/
structure Good (f : E → ℝ) (x : E) : Prop where
  smooth : ContDiffAt ℝ 2 f x
  nonneg : 0 ≤ Δ f x

lemma Good.continuousAt (h : Good f x) : ContinuousAt f x := h.smooth.continuousAt

lemma Good.sub {g : E → ℝ} (h : Good f x) (hg : HarmonicAt g x) : Good (f - g) x := by
  refine ⟨h.smooth.sub hg.1, ?_⟩
  simpa [h.smooth.laplacian_sub hg.1, hg.2.self_of_nhds] using h.nonneg

lemma maximum [Nontrivial E] {K : Set E} (hk : IsCompact K) (hc : ContinuousOn f K)
    (hf : ∀ x ∈ interior K, Good f x) {M : ℝ} (hm : ∀ x ∈ frontier K, f x ≤ M)
    (hx : x ∈ K) : f x ≤ M := by
  let q := fun y : E => ‖y‖ ^ 2
  have cq : ContDiff ℝ 2 q := by
    let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
    have : q = fun y => B y y := funext fun y => (real_inner_self_eq_norm_sq y).symm
    rw [this]; fun_prop
  obtain ⟨C,hC⟩ := hk.bddAbove_image cq.continuous.continuousOn
  have lim : Tendsto (fun ε => M + ε * C) (𝓝[>] (0 : ℝ)) (𝓝 M) := by
    simpa using tendsto_const_nhds (x := M) |>.add
      ((tendsto_nhdsWithin_of_tendsto_nhds (show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id)).mul_const C)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  have cg : ContinuousOn (f + ε • q) K :=
    hc.add (continuousOn_const.smul cq.continuous.continuousOn)
  obtain ⟨y,hy,hymax⟩ := hk.exists_isMaxOn ⟨x,hx⟩ cg
  have hni : y ∉ interior K := by
    intro hi
    have c1 := (hf y hi).smooth
    have c2 : ContDiffAt ℝ 2 (ε • q) y := contDiffAt_const.smul cq.contDiffAt
    apply not_lt_of_ge (nonpos (hymax.isLocalMax (mem_interior_iff_mem_nhds.mp hi)) (c1.add c2))
    rw [c1.laplacian_add c2, laplacian_smul ε cq.contDiffAt, norm_sq, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (hf y hi).nonneg
      (mul_pos hε <| mul_pos (by norm_num) <| Nat.cast_pos.mpr Module.finrank_pos)
  calc f x
      ≤ f x + ε * q x := le_add_of_nonneg_right (mul_nonneg hε.le (sq_nonneg _))
    _ ≤ f y + ε * q y := hymax hx
    _ ≤ M + ε * C := add_le_add (hm y ⟨subset_closure hy,hni⟩)
      (mul_le_mul_of_nonneg_left (hC (Set.mem_image_of_mem _ hy)) hε.le)

open Real Metric

variable {u : ℂ → ℝ} {r R M B : ℝ} {z : ℂ}

/-- Three circles, logarithmic majorant form. -/
lemma three_circles (a b c : ℝ) (hr : 0 < r)
    (h : ∀ z, r ≤ ‖z‖ → ‖z‖ ≤ R → Good u z)
    (small : ∀ z, ‖z‖ = r → u z ≤ a + b * (log r - c))
    (big : ∀ z, ‖z‖ = R → u z ≤ a + b * (log R - c))
    (hz : r ≤ ‖z‖) (hz' : ‖z‖ ≤ R) : u z ≤ a + b * (log ‖z‖ - c) := by
  let v := fun z : ℂ => u z - (a + b * (log ‖z‖ - c))
  let K := closedBall (0 : ℂ) R \ ball 0 r
  have hk : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have km (x : ℂ) : x ∈ K ↔ ‖x‖ ≤ R ∧ r ≤ ‖x‖ := by simp [K]
  have hv : ∀ x ∈ K, Good v x := by
    intro x hx
    obtain ⟨hR,hs⟩ := (km x).mp hx
    have hlog := analyticAt_id.harmonicAt_log_norm (z := x) (norm_pos_iff.mp (hr.trans_le hs))
    exact (h x hs hR).sub ((harmonicAt_const a).add
      ((hlog.sub (harmonicAt_const c)).const_smul (c := b)))
  refine sub_nonpos.mp (maximum (f := v) hk (fun x hx => (hv x hx).continuousAt.continuousWithinAt)
    (fun x hx => hv x (interior_subset hx)) ?_ ((km z).mpr ⟨hz',hz⟩))
  intro x hx
  unfold v
  apply sub_nonpos.mpr
  have hh := frontier_inter_subset (closedBall 0 R) (ball 0 r)ᶜ hx
  rw [frontier_compl] at hh
  rcases hh with hi|hi
  · have he : ‖x‖ = R := by simpa using frontier_closedBall_subset_sphere hi.1
    rw [he]; exact big x he
  · have he : ‖x‖ = r := by simpa using frontier_ball_subset_sphere hi.2
    rw [he]; exact small x he

lemma punct_max (h : ∀ z, z ≠ 0 → ‖z‖ ≤ R → Good u z ∧ u z ≤ B)
    (big : ∀ z, ‖z‖ = R → u z ≤ M) (hz : z ≠ 0) (hz' : ‖z‖ ≤ R) : u z ≤ M := by
  have lim : Tendsto (fun b => M + b * (log ‖z‖ - log R)) (𝓝[<] 0) (𝓝 M) := by
    simpa using (show Continuous (fun b => M + b * (log ‖z‖ - log R)) by fun_prop)
      |>.continuousWithinAt (x := 0) (s := Set.Iio 0)
      |>.tendsto
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with b hb
  obtain ⟨r,hr,hr0,hrz⟩ := ((tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (show b < 0 from hb)
    |>.eventually (eventually_ge_atTop (B - M + b * log R))).and
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT (norm_pos_iff.mpr hz)))).exists
  refine three_circles _ _ _ hr0 (fun w hw hw' =>
    (h w (norm_pos_iff.mp (hr0.trans_le hw)) hw').1) ?_ (by simpa using big) hrz hz'
  intro w hw
  apply (h w (norm_pos_iff.mp (hw.symm ▸ hr0)) (hw.trans_le (hrz.trans hz'))).2.trans
  linarith

/-- Given a fixed upper bound B on a fixed disc and a bound A on a tiny inner circle,
one has (A+o(1)) on a fixed-factor enlargement of that circle. -/
lemma tiny {A ρ : ℝ} (B : ℝ) (hA : A < M) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hR : 0 < R) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ u : ℂ → ℝ,
      (∀ z, ‖z‖ ≤ R → Good u z ∧ u z ≤ B) →
      (∀ z, ‖z‖ = ρ * d → u z ≤ A) →
      (∀ z, ‖z‖ = d → u z < M) := by
  obtain ⟨b,hb,hb0⟩ : ∃ b, A - b * log ρ < M ∧ 0 < b := by
    have he : ∀ᶠ b in 𝓝[>] (0 : ℝ), A - b * log ρ < M :=
      (show Continuous (fun b => A - b * log ρ) from by fun_prop).continuousWithinAt.eventually
        (gt_mem_nhds (by simpa))
    exact (he.and self_mem_nhdsWithin).exists
  filter_upwards [Ioc_mem_nhdsGT hR, (tendsto_log_nhdsGT_zero.const_mul_atBot hb0).eventually
    (eventually_le_atBot (A - B + b * (log R - log ρ)))] with d hd hd'
  intro u hub hua z hz
  refine (three_circles A b (log (ρ * d)) (mul_pos hρ hd.1)
    (fun w _ hw => (hub w hw).1) (by simpa using hua) ?_
    (by rw [hz]; exact mul_le_of_le_one_left hd.1.le hρ') (hz.trans_le hd.2)).trans_lt ?_
  · intro w hw
    apply (hub w hw.le).2.trans
    rw [log_mul hρ.ne' hd.1.ne']
    linarith only [hd']
  · rw [hz, log_mul hρ.ne' hd.1.ne']
    linarith only [hb]

/-! ## A negative power criterion -/

lemma rpow (h : ContDiffAt ℝ 2 f x) (hx : f x ≠ 0) (p : ℝ) :
    Δ (fun y => (f y) ^ p) x =
      p * f x ^ (p - 1 - 1) * (f x * Δ f x + (p - 1) * ‖fderiv ℝ f x‖ ^ 2) := by
  refine (scalar_comp (Real.contDiffAt_rpow_const_of_ne hx) h).trans ?_
  rw [Real.deriv_rpow_const', deriv_const_mul_field, Real.deriv_rpow_const,
    Real.rpow_sub_one hx (p - 1), smul_eq_mul, smul_eq_mul]
  field_simp

private lemma unit_test [Nontrivial E] (L : E →L[ℝ] ℝ) : ∃ e, ‖e‖ = 1 ∧ L e = ‖L‖ := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨x,rfl⟩ := (toDual ℝ E).surjective L
  by_cases hx : x = 0
  · obtain ⟨e,he⟩ := exists_norm_eq E zero_le_one
    exact ⟨e, he, by simp [hx]⟩
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx'], ?_⟩
  rw [map_smul, toDual_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul,
    LinearIsometryEquiv.norm_map]
  field_simp

lemma good_neg_rpow [Nontrivial E] {δ : ℝ} (hδ : 0 ≤ δ) (h : ContDiffAt ℝ 2 f x)
    (hx : 0 < f x)
    (bound : ∀ (c : ℝ) (e : E), ‖e‖ = 1 →
      4 * c * fderiv ℝ f x e ≤ c^2 * ((4 / (1 + δ)) * f x) + Δ f x) :
    Good (fun y => -(f y ^ (-δ))) x := by
  refine ⟨(h.rpow_const_of_ne hx.ne').neg, ?_⟩
  change 0 ≤ Δ (-(fun y => f y ^ (-δ))) x
  rw [laplacian_neg, Pi.neg_apply, rpow h hx.ne', neg_mul, neg_mul, neg_neg]
  apply mul_nonneg (mul_nonneg hδ (Real.rpow_nonneg hx.le _))
  obtain ⟨e,he,ee⟩ := unit_test (fderiv ℝ f x)
  specialize bound ((1 + δ) * ‖fderiv ℝ f x‖ / (2 * f x)) e he
  rw [ee] at bound
  field_simp at bound
  linarith only [bound]

end OAI.NumberTheory.Transcendence.Lap
