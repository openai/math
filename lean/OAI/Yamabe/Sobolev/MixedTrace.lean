module

public import OAI.Yamabe.Sobolev.MixedDef
public import OAI.Yamabe.Sobolev.EvalDefs
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Sobolev.Order
public import OAI.Yamabe.Manifolds.TorusCharts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.Yamabe.Sobolev.MixedCore
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.Surjectivity
import OAI.Yamabe.Sobolev.FlatPullback
import OAI.Yamabe.Sobolev.MixedBasic
public import OAI.Yamabe.Manifolds.Bundle.MixedSections

namespace OAI

/-!
# Coordinate invariance for mixed fields

On the torus we have a local composition theorem for profiles at integer
Sobolev level: composition with a submersion is a bounded operator. Near
the boundary of the domain we still have arbitrary finite-order extensions
of coordinate changes. We put the two together to obtain:

* lifting in arbitrary fixed coordinates;
* precomposition with smooth maps of spatial domains having surjective
  differential, including when the image runs along a domain with boundary.
-/

noncomputable section

open Set Filter Topology Yamabe.Manifolds

namespace Yamabe.Sobolev

section Factoring

variable {X V W : Type} [TopologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Coordinate factorization by finite-order submersion. -/
private def Factors (r : ℕ) (a : X → V) (b : X → W) (x : X) : Prop :=
  ∃ F : V → W,
    ContDiffAt ℝ r F (a x) ∧
    Function.Surjective (fderiv ℝ F (a x)) ∧
    ∀ᶠ y in 𝓝 x, F (a y) = b y

private theorem Factors.symm [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {a : X → V} {b : X → W} {x : X} {r : ℕ}
    (h : Factors r a b x) (hr : r ≠ 0) (ha : ContinuousAt a x)
    (hd : Module.finrank ℝ V = Module.finrank ℝ W) :
    Factors r b a x := by
  let := FiniteDimensional.complete ℝ V
  let := FiniteDimensional.complete ℝ W
  obtain ⟨F, hF, hs, he⟩ := h
  let L := fderiv ℝ F (a x)
  have hi : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) hd).mpr hs
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  have hr' : (r : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hr
  have hdF : HasFDerivAt F (e : V →L[ℝ] W) (a x) := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (hF.differentiableAt hr').hasFDerivAt
  have hdF' := hF.hasStrictFDerivAt' hdF hr'
  let G := hdF'.localInverse F e (a x)
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [← he.self_of_nhds]
    exact hF.to_localInverse hdF hr'
  · rw [← he.self_of_nhds, hdF'.to_localInverse.hasFDerivAt.fderiv]
    exact e.symm.surjective
  · filter_upwards [he, ha.eventually hdF'.eventually_left_inverse] with y hy hg
    rwa [← hy]

end Factoring

sobModels X D
sobModels X' D'

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : X}

/-! ### Extending changes of coordinates -/

namespace LocalProfiles

variable {d : ℕ} {b : X → (ι → ℝ)}

omit [FiniteDimensional ℝ D] [DimensionLEFour D] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] in
/-- A spatial submersion factors smoothly through any good chart, with a
finite-order extension that necessarily has surjective differential. -/
private theorem IsLocalCoordinateAt.factors {a : X → (Fin d → ℝ)} (ha : IsLocalCoordinateAt a x)
    (hb : SmoothAt ⊤ b x) (hs : Function.Surjective (diff b x)) {r : ℕ} (hr : r ≠ 0) :
    Factors r a b x := by
  obtain ⟨ha, s, u, hx, -, hu, he, -⟩ := ha
  have hw : SmoothWithin ⊤ (b ∘ u) s (a x) := by
    have : SmoothAt ⊤ b (u (a x)) := by rwa [he.self_of_nhds.2]
    exact this.comp_smoothWithin hu
  obtain ⟨F, hF, hFu⟩ := hw.extend (k := r) le_top
  rw [insert_eq_of_mem hx] at hFu
  have hFag : F ∘ a =ᶠ[𝓝 x] b := by
    have ht : Tendsto a (𝓝 x) (𝓝[s] (a x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha.continuousAt, he.mono fun _ => And.left⟩
    filter_upwards [he, ht.eventually hFu] with y hy h
    exact h.symm.trans (congrArg b hy.2)
  refine ⟨F, by exact_mod_cast hF.contDiffAt, ?_, hFag⟩
  have hr' : 1 ≤ (r : ℕ∞) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
  have hd : diff b x = (fderiv ℝ F (a x)).comp (diff a x) := by
    rw [diff_congr hFag.symm, diff_comp (hF.of_le hr') (ha.of_le le_top),
      diff_selfModel]
  rw [hd] at hs
  intro y
  obtain ⟨v, hv⟩ := hs y
  exact ⟨diff a x v, hv⟩

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] in
/-- Under the equal-dimension hypothesis we can shuttle back into
canonical good coordinates. -/
private theorem factors_good (hb : SmoothAt ⊤ b x) (hd : Function.Bijective (diff b x))
    {r : ℕ} (hr : r ≠ 0) :
    ∃ d, d ≤ 4 ∧ ∃ a : X → (Fin d → ℝ), IsLocalCoordinateAt a x ∧ Factors r b a x := by
  let d := Module.finrank ℝ D
  let e : D ≃L[ℝ] (Fin d → ℝ) :=
    .ofFinrankEq (by simp [d])
  have ha := good_coord e x
  refine ⟨d, dimension_le_four D, _, ha, (ha.factors hb hd.2 hr).symm hr ha.1.continuousAt ?_⟩
  exact e.toLinearEquiv.finrank_eq.symm.trans
    (LinearEquiv.ofBijective (diff b x).toLinearMap hd).finrank_eq

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] in
private theorem locally_inj (hb : SmoothAt ⊤ b x) (hd : Function.Bijective (diff b x)) :
    ∃ s ∈ 𝓝 x, InjOn b s := by
  obtain ⟨d, -, a, ha, F, -, -, he⟩ := factors_good hb hd (r := 1) one_ne_zero
  obtain ⟨-, t, u, -, -, -, hu, -⟩ := ha
  refine ⟨{y | u (F (b y)) = y}, ?_, ?_⟩
  · filter_upwards [he, hu] with y hy hy'
    rw [hy, hy'.2]
  · exact (show LeftInvOn (u ∘ F) b {y | u (F (b y)) = y} from fun _ h => h).injOn

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] in
private theorem card_le (hs : Function.Surjective (diff b x)) :
    Fintype.card ι ≤ 4 := by
  apply le_trans _ (dimension_le_four D)
  simpa using LinearMap.finrank_le_finrank_of_surjective (f := (diff b x).toLinearMap) hs

omit [FiniteDimensional ℝ D] [DimensionLEFour D] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] in
/-- Replace the torus by Euclidean coordinates. -/
private theorem unwrap {c : X → UnitAddTorus ι} (hc : SmoothAt ⊤ c x) :
    ∃ g : UnitAddTorus ι → (ι → ℝ),
      SmoothAt ⊤ (g ∘ c) x ∧
      diff (g ∘ c) x = diff c x ∧
      torusQuotient ∘ (g ∘ c) = c := by
  let g z := coord (c x) z + torusLog (c x)
  have hs : SmoothAt ⊤ g (c x) :=
    (Smooth.of_contDiff (contDiff_id.add contDiff_const)).comp_smoothAt (smoothAt_coord_self _)
  have he : torusQuotient ∘ (g ∘ c) = c := by
    funext y
    simp only [Function.comp_apply, g, coord_torus, torusQuotient_add, torusQuotient_torusLog, sub_add_cancel]
  refine ⟨g, hs.comp hc, ?_, he⟩
  conv_rhs => rw [← he]
  rw [diff_comp (smooth_torusQuotient _) ((hs.comp hc).of_le le_top), diff_torusQuotient, ContinuousLinearMap.id_comp]

end LocalProfiles

/-! ### Coordinates -/

omit [DimensionLEFour D] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] in
/-- There are smooth coordinates mapping into a torus. -/
public theorem exists_torus_coord (x : X) (hι : Fintype.card ι = Module.finrank ℝ D) :
    ∃ c : X → UnitAddTorus ι, SmoothAt ⊤ c x ∧ Function.Bijective (diff c x) := by
  let e : D ≃L[ℝ] (ι → ℝ) :=
    .ofFinrankEq (by simp [hι])
  have h : SmoothAt ⊤ (e ∘ coord x) x := (SmoothAt.of_contDiff e.contDiff).comp (smoothAt_coord_self x)
  refine ⟨torusQuotient ∘ (e ∘ coord x), (smooth_torusQuotient _).comp h, ?_⟩
  rw [diff_comp (smooth_torusQuotient _) (h.of_le le_top),
    diff_torusQuotient, ContinuousLinearMap.id_comp,
    diff_comp (SmoothAt.of_contDiff e.contDiff) (smoothAt_coord_self x), diff_coord_self,
    ContinuousLinearMap.comp_id, diff_selfModel, e.fderiv]
  exact e.bijective

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] in
/-- Locality of the coordinate criterion, and injectivity on some neighborhood. -/
public theorem eventually_torus_coord {c : X → UnitAddTorus ι}
    (hc : SmoothAt ⊤ c x) (hd : Function.Bijective (diff c x)) :
    ∃ s ∈ 𝓝 x, InjOn c s ∧ ∀ y ∈ s, SmoothAt ⊤ c y ∧ Function.Bijective (diff c y) := by
  obtain ⟨g, hg, he, -⟩ := LocalProfiles.unwrap hc
  obtain ⟨s, hs, hi⟩ := LocalProfiles.locally_inj hg (by rwa [he])
  refine ⟨_, inter_mem hs (hc.eventually.and ((hc.of_le le_top).eventually_bijective hd)),
    ?_, fun _ hy => hy.2⟩
  exact fun _ hy _ hz h => hi hy.1 hz.1 (congrArg g h)

/-! ### Profile transfer -/

variable {P : Type*} [TopologicalSpace P] [Space P]
  {m k : ℕ} [HighOrder m] {n : ℕ∞} {p : P} {s : Set P}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {c : X → UnitAddTorus ι} {f : P → X → E}

namespace LocalProfiles

private theorem high_dim (m : ℕ) [HighOrder m] (hd : Fintype.card ι ≤ 4) :
    (Fintype.card ι : ℝ) / 2 < (m : ℝ) := by
  have : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast high_order m
  have : (Fintype.card ι : ℝ) ≤ 4 := by exact_mod_cast hd
  linarith

omit [Space X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] in
/-- Transfer a profile in coordinates b to coordinates a, given suitable
factorization at finite order. -/
private theorem Profile.transfer {a : X → (ι → ℝ)} {b : X → (κ → ℝ)}
    (hf : Profile k m (torusQuotient ∘ b) f s p x)
    (hp : p ∈ s) (hab : Factors m a b x) (ha : ContinuousAt a x)
    (hι : Fintype.card ι ≤ 4) (hκ : Fintype.card κ ≤ 4) :
    Profile k m (torusQuotient ∘ a) f s p x := by
  obtain ⟨F, hF, hs, he⟩ := hab
  obtain ⟨L, hL⟩ := Modes.exists_pull E (high_dim m hι) (high_dim m hκ) F (a x) hF hs
  obtain ⟨v, hv, he'⟩ := hf
  refine ⟨L ∘ v, fits_clm hv hp L, ?_⟩
  have ht : Tendsto Prod.snd (𝓝[s ×ˢ univ] (p, x)) (𝓝 x) :=
    continuous_snd.continuousAt.continuousWithinAt
  filter_upwards [he', ht.eventually he, ht.eventually (ha.eventually hL)] with z hz hF hL
  simp only [Function.comp_apply]
  rw [hL, hF]
  exact hz

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] in
private theorem of_profile
    (hf : Profile k m c f s p x) (hp : p ∈ s)
    (hc : SmoothAt ⊤ c x) (hd : Function.Surjective (diff c x)) :
    LocalProfiles k m f s p x := by
  obtain ⟨g, hg, he, he'⟩ := unwrap hc
  have hs : Function.Surjective (diff (g ∘ c) x) := by rwa [he]
  rw [iff_profile]
  intro d hd' a ha
  have hm := high_order m
  rw [← he'] at hf
  exact hf.transfer hp (ha.factors hg hs (by omega)) ha.1.continuousAt
    (by simpa using hd') (card_le hs)

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] in
private theorem profile
    (hf : LocalProfiles k m f s p x) (hp : p ∈ s)
    (hc : SmoothAt ⊤ c x) (hd : Function.Bijective (diff c x)) :
    Profile k m c f s p x := by
  obtain ⟨g, hg, he, he'⟩ := unwrap hc
  have hb : Function.Bijective (diff (g ∘ c) x) := by rwa [he]
  have hm := high_order m
  obtain ⟨d, hd', a, ha, h⟩ := factors_good hg hb (r := m) (by omega)
  have hp' := iff_profile.mp hf hd' a ha
  rw [← he']
  exact hp'.transfer hp h hg.continuousAt (card_le hb.2) (by simpa using hd')

end LocalProfiles

section
variable {g : P → Modes ι E m}

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] in
/-- Extract local lift at one point, in fixed torus coordinates. -/
public theorem MixedGerm.lift (hf : MixedGerm k m f s p x) (hp : p ∈ s)
    (hc : SmoothAt ⊤ c x) (hd : Function.Bijective (diff c x)) :
    ∃ g : P → Modes ι E m, Space.Fits k g s p ∧
      ∀ᶠ z in 𝓝[s ×ˢ univ] (p, x), (g z.1).eval (c z.2) = f z.1 z.2 := by
  exact LocalProfiles.profile ((MixedGerm.iff_localProfiles hp).mp hf) hp hc hd

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] in
public theorem MixedGerm.of_lift (hp : p ∈ s) (hc : SmoothAt ⊤ c x)
    (hd : Function.Surjective (diff c x)) (hg : Space.Fits k g s p)
    (he : ∀ᶠ z in 𝓝[s ×ˢ univ] (p, x), (g z.1).eval (c z.2) = f z.1 z.2) :
    MixedGerm k m f s p x := by
  exact (MixedGerm.iff_localProfiles hp).mpr (LocalProfiles.of_profile ⟨g, hg, he⟩ hp hc hd)

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] in
public theorem MixedGerm.of_eval (hp : p ∈ s) (hc : SmoothAt ⊤ c x)
    (hd : Function.Surjective (diff c x)) (hg : Space.Fits k g s p) :
    MixedGerm k m (fun q y => (g q).eval (c y)) s p x :=
  MixedGerm.of_lift hp hc hd hg (Eventually.of_forall fun _ => rfl)

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] in
/-- A lift in fixed coordinates suffices. -/
public theorem MixedRegularityWithin.of_lift (hc : SmoothAt ⊤ c x)
    (hd : Function.Surjective (diff c x)) (hg : SmoothWithin n g s p)
    (he : ∀ᶠ z in 𝓝[insert p s ×ˢ univ] (p, x), (g z.1).eval (c z.2) = f z.1 z.2) :
    MixedRegularityWithin n m f s p x := by
  constructor
  have hl : Tendsto Prod.fst (𝓝[insert p s ×ˢ univ] (p, x)) (𝓝[insert p s] p) := by
    rw [nhdsWithin_prod_eq]
    exact tendsto_fst
  have hr : Tendsto Prod.snd (𝓝[insert p s ×ˢ univ] (p, x)) (𝓝 x) :=
    continuous_snd.continuousAt.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, hl.eventually hg.test,
    eventually_eventually_nhdsWithin.mpr he, hr.eventually hc.eventually,
    hr.eventually ((hc.of_le le_top).eventually_surjective hd)]
    with z hz hg he hc hd k hk
  exact MixedGerm.of_lift hz.1 hc hd (hg.of_le hk) he

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] in
public theorem MixedRegularityWithin.of_eval (hc : SmoothAt ⊤ c x)
    (hd : Function.Surjective (diff c x)) (hg : SmoothWithin n g s p) :
    MixedRegularityWithin n m (fun q y => (g q).eval (c y)) s p x :=
  MixedRegularityWithin.of_lift hc hd hg (Eventually.of_forall fun _ => rfl)

end

/-! ### Spatial pullback -/

variable {g : X → X'}

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [T2Space X']
    [SecondCountableTopology X'] [LocallyCompactSpace X'] [Unparameterized X'] [Space P] in
private theorem pull_tendsto (hg : SmoothAt ⊤ g x) (s : Set P) (p : P) :
    Tendsto (Prod.map (@id P) g) (𝓝[s ×ˢ univ] (p, x)) (𝓝[s ×ˢ univ] (p, g x)) := by
  rw [nhdsWithin_prod_eq, nhdsWithin_prod_eq, nhdsWithin_univ, nhdsWithin_univ]
  exact tendsto_id.prodMap hg.continuousAt

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [T2Space X']
    [SecondCountableTopology X'] [LocallyCompactSpace X'] in
private theorem LocalProfiles.pull_spatial {f : P → X' → E}
    (hf : LocalProfiles k m f s p (g x)) (hp : p ∈ s)
    (hg : SmoothAt ⊤ g x) (hd : Function.Surjective (diff g x)) :
    LocalProfiles k m (fun q y => f q (g y)) s p x := by
  obtain ⟨d, c, hc, hc'⟩ : ∃ (d : ℕ) (c : X' → UnitAddTorus (Fin d)),
      SmoothAt ⊤ c (g x) ∧ Function.Bijective (diff c (g x)) :=
    ⟨Module.finrank ℝ D', exists_torus_coord (g x) (Fintype.card_fin _)⟩
  obtain ⟨v, hv, he⟩ := hf.profile hp hc hc'
  refine LocalProfiles.of_profile (c := c ∘ g) (f := fun q y => f q (g y))
    ⟨v, hv, (pull_tendsto hg s p).eventually he⟩ hp (hc.comp hg) ?_
  rw [diff_comp (hc.of_le le_top) (hg.of_le le_top)]
  exact hc'.2.comp hd

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [T2Space X']
    [SecondCountableTopology X'] [LocallyCompactSpace X'] in
private theorem MixedGerm.pull_spatial {Y : Type*} [TopologicalSpace Y] [Space Y]
    {f : P → X' → Y}
    (hf : MixedGerm k m f s p (g x)) (hp : p ∈ s)
    (hg : SmoothAt ⊤ g x) (hd : Function.Surjective (diff g x)) :
    MixedGerm k m (fun q y => f q (g y)) s p x := by
  cases hf with
  | @mk _ _ _ _ _ _ _ _ v t F hh hv hψ he =>
    exact .mk (g := fun q y => v q (g y)) (t := t) (F := F)
      hh (LocalProfiles.pull_spatial (f := v) hv hp hg hd) hψ ((pull_tendsto hg s p).eventually he)

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [T2Space X']
    [SecondCountableTopology X'] [LocallyCompactSpace X'] in
/-- Spatial pullback along a smooth map, submersive at the base point. -/
public theorem MixedRegularityWithin.pull {Y : Type*} [TopologicalSpace Y] [Space Y]
    {f : P → X' → Y}
    (hf : MixedRegularityWithin n m f s p (g x))
    (hg : SmoothAt ⊤ g x) (hd : Function.Surjective (diff g x)) :
    MixedRegularityWithin n m (fun q y => f q (g y)) s p x := by
  constructor
  have hr : Tendsto Prod.snd (𝓝[insert p s ×ˢ univ] (p, x)) (𝓝 x) :=
    continuous_snd.continuousAt.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, (pull_tendsto hg (insert p s) p).eventually hf.test,
    hr.eventually hg.eventually,
    hr.eventually ((hg.of_le le_top).eventually_surjective hd)]
    with z hz h hg hd k hk
  exact (h k hk).pull_spatial hz.1 hg hd

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [T2Space X']
    [SecondCountableTopology X'] [LocallyCompactSpace X'] in
public theorem _root_.OAI.Yamabe.Manifolds.Bundle.MixedSectionWithin.pull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : VectorBundle X' E} {f : P → X' → E}
    (hf : b.MixedSectionWithin n m f s p (g x))
    (hg : SmoothAt ⊤ g x) (hd : Function.Surjective (diff g x)) :
    (b.pull g).MixedSectionWithin n m (fun q y => f q (g y)) s p x :=
  MixedRegularityWithin.pull hf hg hd

end Yamabe.Sobolev

end
end OAI
