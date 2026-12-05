module
public import OAI.Yamabe.Boundary.JetLinear
import OAI.Yamabe.Manifolds.SmoothWithin.PartialDerivative
import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Boundary.TorusJetSplit
import OAI.Yamabe.Boundary.JointJetExtension
import OAI.Yamabe.Sobolev.Eval
import OAI.Yamabe.Boundary.JetLemmas
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Sobolev.MixedTrace
import OAI.Yamabe.Sobolev.MixedBasic
import OAI.Yamabe.Sobolev.LocalModes
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace OAI

/-!
Smooth superposition with two matching inputs preserves matching through
the same order k.

* The output jets depend continuously on an H^m input by the local Sobolev
  calculus, compact extension, and bounded traces.
* For inputs of regularity 16 + k use induction: a normal derivative
  lowers k by one, and its chain rule expression is itself a smooth
  superposition.
* Approximate the two inputs simultaneously by smooth fields still matching
  through k, and pass to the limit.
-/

namespace Yamabe.Boundary.Jet

noncomputable section
open Manifolds Sobolev Filter Topology Set TorusJet NormalDerivatives

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {m k : ℕ} [HighOrder m]
  {s t : Side} {f g : TorusCylinder → E} {φ : TorusCylinder × E → F}

/-- Superposition. -/
private abbrev post (φ : TorusCylinder × E → F) (f : TorusCylinder → E) (z : TorusCylinder) :=
    φ (z, f z)

/-- Smoothness at the seam of the input. -/
private abbrev SmoothNearSeam (φ : TorusCylinder × E → F) (f : TorusCylinder → E) :=
  ∀ y, SmoothAt ⊤ φ ((0,y), f (0,y))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem SmoothNearSeam.transfer (hf : SmoothNearSeam φ f) (h : f =ᶠ[nb s] g) :
    SmoothNearSeam φ g := by
  intro y
  rw [← at_zero h y]
  exact hf y

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem post_congr (h : f =ᶠ[nb s] g) :
    post φ f =ᶠ[nb s] post φ g := by
  filter_upwards [h] with z hz
  rw [post, post, hz]

/-! ## Sobolev continuity -/

private abbrev field (u : Bulk m E) := u.eval ∘ periodize

private def seamK : Set TorusCylinder := {0} ×ˢ univ

private lemma compact_seamK : IsCompact seamK :=
  isCompact_singleton.prod isCompact_univ

/-- Lift the output of superposition continuously, near the seam. -/
private theorem lift_post {u : Bulk m E} (h : SmoothNearSeam φ (field u)) :
    ∃ g : Bulk m E → Bulk m F, ContinuousAt g u ∧
      ∀ z ∈ seamK, ∀ᶠ p in 𝓝 (u,z), field (g p.1) p.2 = post φ (field p.1) p.2 := by
  have hd (z : TorusCylinder) := (isInvertible_diff_periodize z).bijective
  have hm (z) (hz : z ∈ seamK) :
      MixedRegularity ⊤ m (fun v => post φ (field v)) u z := by
    rcases z with ⟨t,y⟩
    have ht : t = 0 := hz.1
    subst t
    have he : MixedRegularity ⊤ m (field (m := m) (E := E)) u (0,y) :=
      MixedRegularityWithin.of_eval (g := id) (smooth_periodize _) (hd _).2 smoothWithin_id
    exact (MixedRegularityWithin.space_id.prodMk he).post (g := φ) ((h y).of_le le_top)
  have hi : InjOn periodize seamK := by
    apply injOn_periodize.mono
    exact prod_mono (singleton_subset_iff.mpr ⟨by norm_num,by norm_num⟩) Subset.rfl
  obtain ⟨g, hs, hg⟩ := exists_modes_of_mixedRegularity (by simp) compact_seamK
    (fun z _ => ⟨smooth_periodize z, hd z⟩) hi hm
  exact ⟨g,hs.continuousAt,hg⟩

private lemma uniformize {P : Type} [TopologicalSpace P] {u : P} {Q : P → TorusCylinder → Prop}
    (h : ∀ z ∈ seamK, ∀ᶠ p in 𝓝 (u,z), Q p.1 p.2) :
    ∀ᶠ v in 𝓝 u, ∀ᶠ z in nb .both, Q v z := by
  have h' : ∀ᶠ v in 𝓝 u, ∀ z ∈ seamK, ∀ᶠ p in 𝓝 (v,z), Q p.1 p.2 :=
    compact_seamK.eventually_forall_of_forall_eventually
      (fun z hz => eventually_eventually_nhds.mpr (h z hz))
  filter_upwards [h'] with v hv
  apply nb_of_seam_both
  intro y
  have ht : Tendsto (fun z : TorusCylinder => (v,z)) (𝓝 (0,y)) (𝓝 (v,0,y)) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  exact ht.eventually (hv (0,y) ⟨rfl,trivial⟩)

private theorem post_rep {u : Bulk m E} (h : SmoothNearSeam φ (field u)) :
    ∃ g : Bulk m E → Bulk m F, ContinuousAt g u ∧
      ∀ᶠ v in 𝓝 u, post φ (field v) =ᶠ[nb .both] field (g v) := by
  obtain ⟨g, hc, hg⟩ := lift_post h
  refine ⟨g, hc, ?_⟩
  exact (uniformize hg).mono fun _ h' => EventuallyEq.symm h'

private theorem reg_post {u : Bulk m E} (h : SmoothNearSeam φ (field u)) :
    SobolevGerm m .both (post φ (field u)) := by
  obtain ⟨g, -, hg⟩ := post_rep h
  exact ⟨g u, hg.self_of_nhds⟩

public theorem SobolevGerm.post_aux (hf : SobolevGerm m s f)
    (hφ : ∀ y, SmoothAt ⊤ φ ((0,y), f (0,y))) :
    SobolevGerm m s (fun z => φ (z, f z)) := by
  obtain ⟨u, hu⟩ := hf
  have h : SmoothNearSeam φ (field u) := SmoothNearSeam.transfer hφ hu
  exact ((reg_post h).side s).congr (post_congr hu)

public theorem SobolevGerm.comp (hf : SobolevGerm m s f)
    {ψ : E → F} (hψ : ∀ y, SmoothAt ⊤ ψ (f (0,y))) :
    SobolevGerm m s (fun z => ψ (f z)) :=
  hf.post_aux (φ := ψ ∘ Prod.snd) (fun y => (hψ y).comp_of_eq smoothAt_snd rfl)

public theorem sobolevGerm_of_sa (s : Side) (hf : ∀ y, SmoothAt ⊤ f (0,y)) :
    SobolevGerm m s f :=
  (sobolevGerm_zero (E := ℝ) m s).post_aux (φ := f ∘ Prod.fst) (fun y => (hf y).comp_of_eq smoothAt_fst rfl)

private theorem continuous_coeff_post {u : Bulk m E} (h : SmoothNearSeam φ (field u)) {i}
    (hi : i < m) :
    ContinuousAt (fun v => coeff .both (post φ (field v)) i) u := by
  obtain ⟨g, hc, hg⟩ := post_rep h
  have hcont : ContinuousAt (fun v => (traceL m i (g v)).coef) u := by
    refine continuousAt_pi.mpr fun k => ?_
    simp only [← Modes.coefL_apply]
    exact (Modes.coefL k).continuous.continuousAt.comp
      ((traceL m i).continuous.continuousAt.comp hc)
  exact hcont.congr (hg.mono fun _ hv => (coeff_eq_trace hv hi).symm)

private theorem continuous_field : Continuous
    (fun p : Bulk m E × TorusCylinder => field p.1 p.2) := by
  have h : Continuous (fun p : Bulk m E × TorusCylinder => (p.1, periodize p.2)) :=
    continuous_fst.prodMk (smooth_periodize.continuous.comp continuous_snd)
  have h' := (Modes.continuous_eval_uncurry (E := E) (half_lt m)).comp h
  exact h'

omit [FiniteDimensional ℝ F] in
private theorem SmoothNearSeam.eventually_field {u : Bulk m E} (h : SmoothNearSeam φ (field u)) :
    ∀ᶠ v in 𝓝 u, SmoothNearSeam φ (field v) := by
  have h' : ∀ᶠ v in 𝓝 u, ∀ᶠ z in nb .both, SmoothAt ⊤ φ (z, field v z) := by
    apply uniformize
    intro z hz
    rcases z with ⟨t,y⟩
    have ht : t = 0 := hz.1
    subst t
    have hc := (continuous_snd.prodMk (continuous_field (E := E) (m := m))).continuousAt
      (x := (u,(0,y)))
    exact hc.eventually (h y).eventually
  exact h'.mono fun v hv y => at_zero hv y

/-! ## One normal derivative of a superposition -/

private def dPost (φ : TorusCylinder × E → F) (p : TorusCylinder × E × E) : F :=
  fderiv ℝ (fun w : ℝ × E => φ ((w.1,p.1.2),w.2))
    (p.1.1,p.2.1) (1,p.2.2)

private abbrev pair (f : TorusCylinder → E) (z : TorusCylinder) := (f z, dn .both f z)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma SmoothNearSeam.dPost (h : SmoothNearSeam φ f) :
    SmoothNearSeam (dPost φ) (pair f) := by
  intro y
  let z : TorusCylinder := (0,y)
  let ψ (q : UnitAddTorus (Fin 3) × ℝ × E) := φ ((q.2.1,q.1),q.2.2)
  have hψ : SmoothAt ⊤ ψ (y,0,f z) :=
    (h y).comp_of_eq ((smoothAt_snd.fst.prodMk smoothAt_fst).prodMk smoothAt_snd.snd) rfl
  have hd : SmoothAt ⊤
      (fun p : TorusCylinder × E × E =>
        fderiv ℝ (fun w : ℝ × E => ψ (p.1.2,w)) (p.1.1,p.2.1))
      (z,pair f z) :=
    (hψ.fderiv_right le_top).comp_of_eq
      (smoothAt_fst.snd.prodMk (smoothAt_fst.fst.prodMk smoothAt_snd.fst)) rfl
  exact hd.clm_apply (smoothAt_const.prodMk smoothAt_snd.snd)

omit [FiniteDimensional ℝ E] in
private lemma hasDerivAt_dn {z : TorusCylinder} (hf : SmoothAt 1 f z) :
    HasDerivAt (fun t => f (t,z.2)) (dn .both f z) z.1 := by
  have hz : z ∈ slab .both := slab_both.symm ▸ mem_univ z
  have hs : SmoothAt 1 (fun t => f (t,z.2)) z.1 :=
    hf.comp_of_eq (smoothAt_id.prodMk smoothAt_const) rfl
  rw [dn_eq_derivWithin hz hf.smoothWithin, times, derivWithin_univ]
  exact (hs.contDiffAt.differentiableAt (by simp)).hasDerivAt

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma dn_post {z : TorusCylinder} (hf : SmoothAt 1 f z)
    (hφ : SmoothAt 1 φ (z,f z)) :
    dn .both (post φ f) z = post (dPost φ) (pair f) z := by
  let p (t : ℝ) := (t, f (t,z.2))
  have hp : HasDerivAt p (1,dn .both f z) z.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_dn hf)
  have hψ : SmoothAt 1 (fun w : ℝ × E => φ ((w.1,z.2),w.2)) (p z.1) :=
    hφ.comp_of_eq ((smoothAt_fst.prodMk smoothAt_const).prodMk smoothAt_snd) rfl
  have hs : SmoothAt 1 (post φ f) z :=
    hφ.comp_of_eq (smoothAt_id.prodMk hf) rfl
  exact (hasDerivAt_dn hs).unique
    ((hψ.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hp)

omit [FiniteDimensional ℝ F] in
private lemma dn_post_eventually (hf : SobolevGerm m .both f)
    (hφ : SmoothNearSeam φ f) :
    dn .both (post φ f) =ᶠ[nb .both] post (dPost φ) (pair f) := by
  apply nb_of_seam_both
  intro y
  have hs : SmoothAt 1 f (0,y) := by
    have := hf.sw y
    rw [slab_both] at this
    exact this
  filter_upwards [hs.eventually,
    (continuousAt_id.prodMk hs.continuousAt).eventually (hφ y).eventually]
    with z h₁ h₂
  exact dn_post h₁ (h₂.of_le le_top)

/-! ## Matching for arbitrarily regular inputs -/

local instance instPostHigh : HighOrder 16 := ⟨le_rfl⟩

private theorem post_high (h : MatchingJets (16+k) k .both f .both g)
    (hf : SmoothNearSeam φ f) (hg : SmoothNearSeam φ g) :
    MatchingJets (16+k) k .both (post φ f) .both (post φ g) := by
  induction k generalizing E with
  | zero =>
    exact ⟨h.left.post_aux hf, h.right.post_aux hg, h.le, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    change MatchingJets ((16+k)+1) (k+1) .both f .both g at h
    have hp : MatchingJets (16+k) k .both (pair f) .both (pair g) :=
      ((h.mono (Nat.le_succ _)).lower (Nat.le_add_left _ _) (Nat.le_succ _)).prodMk h.dn
    have hd := ih hp hf.dPost hg.dPost
    refine match_of_dn (m := 16+k) (h.left.post_aux hf) (h.right.post_aux hg) ?_ ?_
    · intro y
      rw [post, post, h.seam (Nat.zero_lt_succ _) y]
    · exact hd.congr (dn_post_eventually h.left hf) (dn_post_eventually h.right hg)

/-! ## Passage by density -/

private lemma coeff_rep {u : Bulk m E} (hu : f =ᶠ[nb s] field u) {i} (hi : i < m) :
    coeff s f i = traceCoefficient u.coef i :=
  (coeff_eq_trace hu hi).trans (coef_traceL hi u)

omit [FiniteDimensional ℝ E] [HighOrder m] in
private lemma reg_rapid {u : Bulk m E} (hu : RapidDecay u.coef) (n : ℕ) :
    SobolevGerm n .both (field u) :=
  ⟨⟨u.coef, hu _⟩, EventuallyEq.refl _ _⟩

private lemma match_rapid {u v : Bulk m E} (hk : k ≤ m) (hu : RapidDecay u.coef)
    (hv : RapidDecay v.coef)
    (h : ∀ i < k, traceCoefficient u.coef i = traceCoefficient v.coef i) :
    MatchingJets (16+k) k .both (field u) .both (field v) := by
  refine ⟨reg_rapid hu _, reg_rapid hv _, Nat.le_add_left _ _, fun i hi => ?_⟩
  rw [coeff_rep (EventuallyEq.refl _ (field u)) (hi.trans_le hk),
    coeff_rep (EventuallyEq.refl _ (field v)) (hi.trans_le hk)]
  exact h i hi

private theorem post_field {u v : Bulk m E} (hk : k ≤ m)
    (h : ∀ i < k, traceCoefficient u.coef i = traceCoefficient v.coef i)
    (hu : SmoothNearSeam φ (field u)) (hv : SmoothNearSeam φ (field v)) :
    MatchingJets m k .both (post φ (field u)) .both (post φ (field v)) := by
  refine ⟨reg_post hu, reg_post hv, hk, fun i hi => ?_⟩
  obtain ⟨a, b, ha, hb, hab⟩ := exists_approx_pair (hasJointExtension E) u v hk h
  have him := hi.trans_le hk
  have ta := (continuous_coeff_post hu him).tendsto.comp ha
  have tb := (continuous_coeff_post hv him).tendsto.comp hb
  refine tendsto_nhds_unique_of_eventuallyEq ta tb ?_
  filter_upwards [ha.eventually hu.eventually_field, hb.eventually hv.eventually_field]
    with n han hbn
  obtain ⟨ra, rb, he⟩ := hab n
  exact (post_high (match_rapid hk ra rb he) han hbn).agrees i hi

public theorem MatchingJets.post_aux (h : MatchingJets m k s f t g)
    (hφ : ∀ y, SmoothAt ⊤ φ ((0,y), f (0,y)))
    (hφ' : ∀ y, SmoothAt ⊤ φ ((0,y), g (0,y))) :
    MatchingJets m k s (fun z => φ (z, f z)) t (fun z => φ (z, g z)) := by
  obtain ⟨u, hu⟩ := h.left
  obtain ⟨v, hv⟩ := h.right
  change f =ᶠ[nb s] field u at hu
  change g =ᶠ[nb t] field v at hv
  have he : ∀ i < k, traceCoefficient u.coef i = traceCoefficient v.coef i := by
    intro i hi
    have him := hi.trans_le h.le
    rw [← coeff_rep hu him, ← coeff_rep hv him]
    exact h.agrees i hi
  have hp := post_field h.le he (SmoothNearSeam.transfer hφ hu) (SmoothNearSeam.transfer hφ' hv)
  have hp' := (hp.left.match_side s .both h.le).trans
    (hp.trans (hp.right.match_side .both t h.le))
  exact hp'.congr (post_congr hu) (post_congr hv)

public theorem MatchingJets.comp (h : MatchingJets m k s f t g)
    {ψ : E → F} (hψ : ∀ y, SmoothAt ⊤ ψ (f (0,y)))
    (hψ' : ∀ y, SmoothAt ⊤ ψ (g (0,y))) :
    MatchingJets m k s (fun z => ψ (f z)) t (fun z => ψ (g z)) :=
  h.post_aux (φ := ψ ∘ Prod.snd)
    (fun y => (hψ y).comp_of_eq smoothAt_snd rfl) (fun y => (hψ' y).comp_of_eq smoothAt_snd rfl)

end
end Yamabe.Boundary.Jet

end OAI

namespace OAI

/-! Smooth superposition preserves matching jets. -/

namespace Yamabe.Boundary.Jet

public section
open Manifolds Sobolev

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {m k : ℕ} [HighOrder m]
  {s t : Side} {f g : TorusCylinder → E}

theorem SobolevGerm.post (hf : SobolevGerm m s f)
    {φ : TorusCylinder × E → F} (hφ : ∀ y, SmoothAt ⊤ φ ((0,y), f (0,y))) :
    SobolevGerm m s (fun z => φ (z, f z)) :=
  hf.post_aux hφ

theorem MatchingJets.post (h : MatchingJets m k s f t g)
    {φ : TorusCylinder × E → F} (hφ : ∀ y, SmoothAt ⊤ φ ((0,y), f (0,y)))
    (hφ' : ∀ y, SmoothAt ⊤ φ ((0,y), g (0,y))) :
    MatchingJets m k s (fun z => φ (z, f z)) t (fun z => φ (z, g z)) :=
  h.post_aux hφ hφ'

theorem MatchingJets.post_smooth (h : MatchingJets m k s f t g)
    {φ : TorusCylinder × E → F} (hφ : Smooth ⊤ φ) :
    MatchingJets m k s (fun z => φ (z, f z)) t (fun z => φ (z, g z)) :=
  h.post (φ := φ) (fun _ => hφ _) (fun _ => hφ _)

theorem MatchingJets.comp_smooth (h : MatchingJets m k s f t g)
    {φ : E → F} (hφ : Smooth ⊤ φ) :
    MatchingJets m k s (fun z => φ (f z)) t (fun z => φ (g z)) :=
  h.comp (ψ := φ) (fun _ => hφ _) (fun _ => hφ _)

end

end Yamabe.Boundary.Jet

end OAI
