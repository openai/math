module

public import OAI.Yamabe.Sobolev.MixedCoreDef
public import OAI.Yamabe.Sobolev.EvalDefs
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Sobolev.Order
public import OAI.Yamabe.Manifolds.TorusQuotient
import OAI.Yamabe.Sobolev.SobolevEmbedding
import OAI.Yamabe.Sobolev.Superposition
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.ConvexConstraints
import OAI.Yamabe.Manifolds.BumpExistence

namespace OAI

/-!
# Mixed fields: finite vector targets

We reason pointwise with `Fits` and in single coordinates with `Profile`.
Change of spatial coordinates is not needed for these results.

Key operations:

* Use linear operators on Fourier profiles to lower the Sobolev order or
  form products.
* Use local superposition to compose in the output variable with a smooth
  family of smooth maps.
* Lift the spatial coordinate function itself to a constant torus profile,
  and deduce the introduction rule for jointly smooth functions.
* Exhibit a good chart at each point of a domain. With this,
  deduce ordinary regularity from `LocalProfiles`.
-/

noncomputable section

open Set Filter Topology Yamabe.Manifolds

namespace Yamabe.Sobolev.LocalProfiles

open Space

variable {X : Type} {P Q E F : Type*}
  [TopologicalSpace P] [Space P] [TopologicalSpace Q] [Space Q]
  [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k m j r : ℕ} {p : P} {x : X} {s : Set P} {f : P → X → E}

variable {ι : Type} [Fintype ι]

/-! ### Formulation with torus profiles -/

@[expose] public def Profile (k m : ℕ) (c : X → UnitAddTorus ι)
    (f : P → X → E) (s : Set P) (p : P) (x : X) : Prop :=
  ∃ g : P → Modes ι E m, Fits k g s p ∧
    ∀ᶠ z in 𝓝[s ×ˢ univ] (p, x), (g z.1).eval (c z.2) = f z.1 z.2

private theorem read_eq_eval {d : ℕ} {r : ℝ} (v : Modes (Fin d) E r) (a : Fin d → ℝ) :
    read v a = v.eval (torusQuotient a) := by
  simp only [read, Modes.eval, synthesize, cas_twrap]

public theorem iff_profile :
    LocalProfiles k m f s p x ↔
    ∀ {d : ℕ}, d ≤ 4 → ∀ a : X → (Fin d → ℝ), IsLocalCoordinateAt a x →
      Profile k m (torusQuotient ∘ a) f s p x := by
  simp only [LocalProfiles, Profile, Function.comp_apply, read_eq_eval]

/-! ### Elementary operations -/

public theorem congr {f' : P → X → E} (hf : LocalProfiles k m f s p x)
    (he : ∀ᶠ z in 𝓝[s ×ˢ univ] (p, x), f' z.1 z.2 = f z.1 z.2) :
    LocalProfiles k m f' s p x := by
  intro d hd t ht
  obtain ⟨g, hg, h⟩ := hf hd t ht
  exact ⟨g, hg, (h.and he).mono fun _ hh => hh.1.trans hh.2.symm⟩

public theorem mono {s' : Set P} (hf : LocalProfiles k m f s p x) (h : s ∈ 𝓝[s'] p) :
    LocalProfiles k m f s' p x := by
  intro d hd t ht
  obtain ⟨g, hg, he⟩ := hf hd t ht
  refine ⟨g, hg.mono_of_mem_nhdsWithin h, he.filter_mono ?_⟩
  rw [nhdsWithin_prod_eq, nhdsWithin_prod_eq]
  exact Filter.prod_mono (nhdsWithin_le_of_mem h) le_rfl

public theorem reparam {q : Q} {t : Set Q} {g : Q → P} (hf : LocalProfiles k m f s (g q) x)
    (hg : Fits k g t q) (hq : q ∈ t) (hin : ∀ᶠ r in 𝓝[t] q, g r ∈ s) :
    LocalProfiles k m (fun r y => f (g r) y) t q x := by
  intro d hd a ha
  obtain ⟨v, hv, he⟩ := hf hd a ha
  refine ⟨v ∘ g, hv.comp hg hin hq, ?_⟩
  have H : Tendsto (Prod.map g (@id X)) (𝓝[t ×ˢ univ] (q, x)) (𝓝[s ×ˢ univ] (g q, x)) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_prod_eq]
    exact (tendsto_nhdsWithin_iff.mpr ⟨hg.continuous, hin⟩).prodMap tendsto_id
  exact H.eventually he

public theorem freeze {t : Set Q} {q : Q} (hf : LocalProfiles k m f s p x) (hp : p ∈ s) :
    LocalProfiles j m (fun _ => f p) t q x := by
  intro d hd a ha
  obtain ⟨v, _, he⟩ := hf hd a ha
  refine ⟨fun _ => v p, fits_const, ?_⟩
  have H : Tendsto (Prod.map (fun _ => p) (@id X)) (𝓝[t ×ˢ univ] (q, x)) (𝓝[s ×ˢ univ] (p, x)) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_prod_eq]
    exact (tendsto_const_nhdsWithin hp).prodMap tendsto_id
  exact H.eventually he

public theorem zero : LocalProfiles k m (fun _ _ => (0 : E)) s p x := by
  intro d hd a ha
  refine ⟨0, fits_const, Eventually.of_forall ?_⟩
  intro z
  simp [read]

public theorem fits_clm {f : P → E} (hf : Fits k f s p) (hp : p ∈ s) (L : E →L[ℝ] F) :
    Fits k (L ∘ f) s p :=
  (Smooth.of_contDiff L.contDiff).fits.comp hf (Eventually.of_forall fun _ => trivial) hp

private theorem fits_congr {f g : P → Q} (h : Fits k f s p) (hp : p ∈ s)
    (he : f =ᶠ[𝓝[s] p] g) : Fits k g s p :=
  h.congr_of_eventuallyEq he.symm (he.symm.self_of_nhdsWithin hp)

private theorem fits_prodMap {U V : Type*} [TopologicalSpace U] [Space U] [TopologicalSpace V]
    [Space V] {q : Q} {t : Set Q} {f : P → U} {g : Q → V} {n : ℕ∞}
    (hf : Fits n f s p) (hg : Fits n g t q) (h : (p, q) ∈ s ×ˢ t) :
    Fits n (Prod.map f g) (s ×ˢ t) (p, q) :=
  (hf.comp fits_fst (eventually_nhdsWithin_of_forall fun _ hz => hz.1) h).prodMk
    (hg.comp fits_snd (eventually_nhdsWithin_of_forall fun _ hz => hz.2) h)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
public theorem of_le (hf : LocalProfiles k m f s p x) (hp : p ∈ s) (hj : j ≤ k) (hr : r ≤ m) :
    LocalProfiles j r f s p x := by
  intro d hd a ha
  obtain ⟨v, hv, he⟩ := hf hd a ha
  let L : Modes (Fin d) E m →L[ℝ] Modes (Fin d) E r := Modes.lower (by exact_mod_cast hr)
  refine ⟨L ∘ v, ?_, ?_⟩
  · exact fits_clm (hv.of_le (by exact_mod_cast hj)) hp L
  · filter_upwards [he] with z hz
    simpa only [read, Function.comp_apply, L, Modes.coef_lower] using hz

variable [HighOrder m]
  {d : ℕ} {a : X → (Fin d → ℝ)}

omit [HighOrder m] in
private theorem card_lt (hd : d ≤ 4) (hr : j + 3 ≤ m) :
    (Fintype.card (Fin d) : ℝ) / 2 + (j : ℝ) < (m : ℝ) := by
  have hj : (j : ℝ) + 3 ≤ (m : ℝ) := by exact_mod_cast hr
  have hd' : (d : ℝ) ≤ 4 := by exact_mod_cast hd
  rw [Fintype.card_fin]
  linarith

private theorem card_ok (hd : d ≤ 4) : (Fintype.card (Fin d) : ℝ) / 2 < (m : ℝ) := by
  simpa using card_lt (m := m) (j := 0) hd ((by decide : 3 ≤ 16).trans (high_order m))

omit [HighOrder m] in
private theorem Profile.joint
    (hf : Profile k m (torusQuotient ∘ a) f s p x)
    (hd : d ≤ 4) (ha : SmoothAt ⊤ a x) (hp : p ∈ s) (hj : j ≤ k) (hr : j + 3 ≤ m) :
    Fits j (fun z => f z.1 z.2) (s ×ˢ univ) (p, x) := by
  obtain ⟨v, hv, he⟩ := hf
  let V := Modes (Fin d) E m
  have hpx : (p, x) ∈ s ×ˢ univ := ⟨hp, trivial⟩
  have hm : Fits j (fun z => (v z.1, a z.2)) (s ×ˢ univ) (p, x) :=
    fits_prodMap (hv.of_le (by exact_mod_cast hj)) (ha.fits.of_le le_top) hpx
  have heval : Smooth j (fun z : V × (Fin d → ℝ) => z.1.eval (torusQuotient z.2)) :=
    Smooth.of_contDiff (by exact_mod_cast Modes.contDiff_eval_joint (E := E) (card_lt hd hr))
  exact fits_congr (heval.fits.comp hm (Eventually.of_forall fun _ => trivial) hpx) hpx he

public theorem prodMk {g : P → X → F} (hf : LocalProfiles k m f s p x)
    (hg : LocalProfiles k m g s p x) (hp : p ∈ s) :
    LocalProfiles k m (fun r y => (f r y, g r y)) s p x := by
  rw [iff_profile] at hf hg ⊢
  intro d hd a ha
  obtain ⟨u, hu, heu⟩ := hf hd a ha
  obtain ⟨v, hv, hev⟩ := hg hd a ha
  let i := Modes.map (ι := Fin d) (s := m) (ContinuousLinearMap.inl ℝ E F)
  let j := Modes.map (ι := Fin d) (s := m) (ContinuousLinearMap.inr ℝ E F)
  refine ⟨fun q => i (u q) + j (v q), ?_, ?_⟩
  · exact fits_clm (hu.prodMk hv) hp (i.coprod j)
  · have hc := card_ok (m := m) hd
    filter_upwards [heu, hev] with z hz hz'
    dsimp only [i, j]
    rw [Modes.eval_add hc, Modes.eval_map hc, Modes.eval_map hc, Pi.add_apply, hz, hz']
    exact Prod.ext (add_zero _) (zero_add _)

/-! ### Local superposition -/

/-- Compose with a smooth map, in a single coordinate chart.

`superpose_local` gives a C^k operation on profiles with the right pointwise formula
when both inputs are near the center and in the smoothness set.
-/
private theorem Profile.post
    {h : P → Q} {ψ : Q × E → F} {t : Set (Q × E)}
    (hf : Profile k m (torusQuotient ∘ a) f s p x)
    (hd : d ≤ 4) (ha : SmoothAt ⊤ a x)
    (hp : p ∈ s) (hh : Fits k h s p)
    (hψ : Fits (k + m) ψ t (h p, f p x))
    (hin : ∀ᶠ z in 𝓝[s ×ˢ univ] (p, x), (h z.1, f z.1 z.2) ∈ t) :
    Profile k m (torusQuotient ∘ a) (fun q y => ψ (h q, f q y)) s p x := by
  have H := high_order m
  have hfcont := (hf.joint hd ha hp (Nat.zero_le k) (by omega)).continuous
  obtain ⟨v, hv, he⟩ := hf
  have hd' : (Fintype.card (Fin d) : ℝ) / 2 + 1 < (m : ℝ) := by
    simpa using card_lt (j := 1) (m := m) hd (by omega)
  obtain ⟨G, hG, hloc⟩ := superpose_local (Fin d) hd' hψ
  refine ⟨fun q => G (h q, v q), ?_, ?_⟩
  · exact (hG (v p)).comp (f := fun q => (h q, v q)) (hh.prodMk hv)
      (Eventually.of_forall fun _ => trivial) hp
  · have hfst : Tendsto Prod.fst (𝓝[s ×ˢ univ] (p, x)) (𝓝[s] p) := by
      rw [nhdsWithin_prod_eq]
      exact tendsto_fst
    have ht : Tendsto (fun z => (h z.1, f z.1 z.2))
        (𝓝[s ×ˢ univ] (p, x)) (𝓝[t] (h p, f p x)) := by
      rw [tendsto_nhdsWithin_iff, nhds_prod_eq]
      exact ⟨(hh.continuous.tendsto.comp hfst).prodMk hfcont.tendsto, hin⟩
    filter_upwards [he, ht.eventually hloc] with z hz hG
    exact hG _ _ hz

public theorem postW {h : P → Q} {ψ : Q × E → F} {t : Set (Q × E)}
    (hf : LocalProfiles k m f s p x) (hp : p ∈ s) (hh : Fits k h s p)
    (hψ : Fits (k + m) ψ t (h p, f p x))
    (hin : ∀ᶠ z in 𝓝[s ×ˢ univ] (p, x), (h z.1, f z.1 z.2) ∈ t) :
    LocalProfiles k m (fun r y => ψ (h r, f r y)) s p x := by
  rw [iff_profile] at hf ⊢
  intro d hd a ha
  exact (hf hd a ha).post hd ha.1 hp hh hψ hin

/-- In its own coordinates, a coordinate map has a constant profile:
extend a local inverse of the periodization smoothly to the whole torus. -/
private theorem profile_self (hd : d ≤ 4) (ha : SmoothAt ⊤ a x) :
    Profile k m (torusQuotient ∘ a) (fun _ => a) s p x := by
  obtain ⟨u, hu, hlu⟩ : ∃ u : UnitAddTorus (Fin d) → (Fin d → ℝ),
      SmoothAt ⊤ u (torusQuotient (a x)) ∧ ∀ᶠ v in 𝓝 (a x), u (torusQuotient v) = v := by
    obtain ⟨u, hu⟩ := localDiffeomorphismAt_torusQuotient (n := ⊤) (a x)
    exact ⟨u, hu.inv_smoothAt, hu.left⟩
  obtain ⟨g, hg, he⟩ := hu.cutoff_extension
  let v := modeOf (m : ℝ) g
  have hv : v.eval = g := eval_modeOf (card_ok hd) hg.continuous
    (weightedSquareSummable_hartleyCoefficient_of_contDiff_infty (hg.comp smooth_torusQuotient).contDiff _)
  refine ⟨fun _ => v, fits_const, ?_⟩
  have ht : Tendsto (fun z => a z.2) (𝓝[s ×ˢ univ] (p, x)) (𝓝 (a x)) :=
    ha.continuousAt.tendsto.comp continuous_snd.continuousAt.continuousWithinAt
  filter_upwards [ht.eventually hlu, ((continuous_torusQuotient.tendsto _).comp ht).eventually he]
    with z hleft hgu
  rw [hv, Function.comp_apply]
  exact hgu.trans hleft

public theorem of_joint (hp : p ∈ s)
    (h : Fits (k + m) (fun z => f z.1 z.2) (s ×ˢ univ) (p, x)) :
    LocalProfiles k m f s p x := by
  rw [iff_profile]
  intro d hd a ha
  obtain ⟨ha, t, u, hx, -, hu, hlu, -⟩ := ha
  let ψ (z : P × (Fin d → ℝ)) := f z.1 (u z.2)
  have hψ : Fits (k + m) ψ (s ×ˢ t) (p, a x) := by
    let θ := Prod.map (@id P) u
    have hθ : Fits (k + m) θ (s ×ˢ t) (p, a x) :=
      fits_prodMap fits_id (hu.fits.of_le le_top) ⟨hp, hx⟩
    have he : (p, x) = θ (p, a x) := Prod.ext rfl (hlu.self_of_nhds.2.symm)
    rw [he] at h
    exact h.comp hθ (eventually_mem_nhdsWithin.mono fun _ hz => ⟨hz.1, trivial⟩) ⟨hp, hx⟩
  have hsnd : Tendsto Prod.snd (𝓝[s ×ˢ univ] (p, x)) (𝓝 x) :=
    continuous_snd.continuousAt.continuousWithinAt
  have hin : ∀ᶠ z in 𝓝[s ×ˢ univ] (p, x), (z.1, a z.2) ∈ s ×ˢ t := by
    filter_upwards [self_mem_nhdsWithin, hsnd.eventually hlu] with z hz h
    exact ⟨hz.1, h.1⟩
  obtain ⟨v, hv, he⟩ :=
    (profile_self (k := k) (m := m) hd ha).post hd ha hp fits_id hψ hin
  refine ⟨v, hv, ?_⟩
  filter_upwards [he, hsnd.eventually hlu] with z hz hz'
  exact hz.trans (congrArg (f z.1) hz'.2)

/-! ### Obtaining good charts and deducing regularity -/

section Coord

variable {D : Type} [Model X D] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Unparameterized X] [RegularModel X ⊤]

/-- Canonical good chart after choice of basis in the tangent model. -/
public theorem good_coord (e : D ≃L[ℝ] (Fin d → ℝ)) (x : X) :
    IsLocalCoordinateAt (fun y => e (coord x y)) x := by
  have hx : coord x x ∈ leafTarget x := mem_leafTarget x
  refine ⟨(SmoothAt.of_contDiff e.contDiff).comp (smoothAt_coord_self x), e '' leafTarget x, inverseCoord x ∘ e.symm,
    mem_image_of_mem _ hx, ?_, ?_, ?_, ?_⟩
  · exact e.uniqueDiffOn_image (uniqueDiffOn_leafTarget x) _ (mem_image_of_mem _ hx)
  · refine (smoothWithin_inverseCoord x).comp_of_eq (SmoothWithin.of_contDiff e.symm.contDiff) ?_ (e.symm_apply_apply _)
    rintro _ ⟨z, hz, rfl⟩
    rwa [e.symm_apply_apply]
  · filter_upwards [chartSource_mem x] with y hy
    rw [Function.comp_apply, e.symm_apply_apply]
    exact ⟨mem_image_of_mem _ ⟨y, ⟨hy, Unparameterized.leaf ..⟩, rfl⟩, inverseCoord_coord_plain hy⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨v, hv, rfl⟩ := hz
    rw [Function.comp_apply, e.symm_apply_apply, coord_inverseCoord hv]

end Coord

variable [Domain X]

public theorem exists_good (x : X) : ∃ d, d ≤ 4 ∧ ∃ t : X →
    (Fin d → ℝ), IsLocalCoordinateAt t x := by
  cases domain X with
  | intro D =>
    exact ⟨Module.finrank ℝ D, dimension_le_four D, _, good_coord (.ofFinrankEq (by simp)) x⟩

omit [HighOrder m] in
public theorem joint (hf : LocalProfiles k m f s p x) (hp : p ∈ s) (hj : j ≤ k) (hr : j + 3 ≤ m) :
    Fits j (fun z => f z.1 z.2) (s ×ˢ univ) (p, x) := by
  obtain ⟨d, hd, a, ha⟩ := exists_good x
  exact (iff_profile.mp hf hd a ha).joint hd ha.1 hp hj hr

public theorem continuous (hf : LocalProfiles k m f s p x) (hp : p ∈ s) :
    ContinuousWithinAt (fun z => f z.1 z.2) (s ×ˢ univ) (p, x) := by
  have hm := high_order m
  exact (hf.joint hp (Nat.zero_le k) (by omega)).continuous

public theorem left (hf : LocalProfiles k m f s p x) (hp : p ∈ s) :
    Fits k (fun r => f r x) s p := by
  obtain ⟨d, hd, a, ha⟩ := exists_good x
  obtain ⟨v, hv, he⟩ := iff_profile.mp hf hd a ha
  let L : Modes (Fin d) E m →L[ℝ] E := Modes.evalAt (card_ok hd) (torusQuotient (a x))
  refine fits_congr (fits_clm hv hp L) hp ?_
  have ht : Tendsto (fun q => (q, x)) (𝓝[s] p) (𝓝[s ×ˢ univ] (p, x)) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact tendsto_id.prodMk tendsto_const_nhds
  filter_upwards [ht.eventually he] with q hq
  rw [Function.comp_apply]
  simpa only [L, Modes.evalAt_apply, Function.comp_apply] using hq

omit [HighOrder m] in
public theorem right (hf : LocalProfiles k m f s p x) (hp : p ∈ s) (hr : j + 3 ≤ m) :
    Fits j (f p) univ x := by
  have h : LocalProfiles j m (fun _ => f p) s p x := hf.freeze hp
  have hg : Fits j (fun y => (p, y)) univ x :=
    fits_const.prodMk fits_id
  exact (h.joint hp le_rfl hr).comp hg (Eventually.of_forall fun _ => ⟨hp, trivial⟩) (mem_univ _)

end Yamabe.Sobolev.LocalProfiles

end

end OAI
