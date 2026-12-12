module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.BorelHartogs
public import OAI.NumberTheory.Transcendence.Geo.An.ChowSpec
public import OAI.NumberTheory.Transcendence.Geo.An.Smooth
public import OAI.NumberTheory.Transcendence.Geo.An.SNCDense
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
public import OAI.NumberTheory.Transcendence.Geo.Proj.Relative
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Algebraizing maps from curves with puncture limits

Use resolution and Chow's theorem. Related to Two/Jac/Algebraize
(which treats curves defined over qbar).
The last theorem `complex` combines this curve result with a separate
line test (`Borel.Hartogs`) to give generic rationality in all dimensions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Borel

open Filter Topology

open Analytic CategoryTheory AlgebraicGeometry

variable {ι : Type} [Finite ι]

section extension
variable {U X : Type} [TopologicalSpace U] [Plots U] [TopologicalSpace X] [Plots X]

def LimitTest (f : U → CP ι) : Prop :=
  ∀ h : ℂ → U, (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → HolAt h z) →
    ∃ l, Tendsto (f ∘ h) (𝓝[≠] 0) (𝓝 l)

omit [Finite ι] in
theorem LimitTest.comp {f : U → CP ι} (hf : LimitTest f) {p : X → U} (hp : ∀ x, HolAt p x) :
    LimitTest (f ∘ p) :=
  fun h hh => hf (p ∘ h) fun z a b => (hp _).comp (hh z a b)

omit [Finite ι] in
theorem LimitTest.germ {f : U → CP ι} (hf : LimitTest f)
    (h : ℂ → U) (hh : ∀ᶠ z in 𝓝[≠] 0, HolAt h z) :
    ∃ l, Tendsto (f ∘ h) (𝓝[≠] 0) (𝓝 l) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hh
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hall (z : ℂ) (hz : 0 < ‖z‖) (hz' : ‖z‖ < 1) : HolAt h (z * r) := by
    refine hball ⟨?_, mul_ne_zero (norm_pos_iff.mp hz) hr'⟩
    simpa [Metric.mem_ball, abs_of_pos hr] using mul_lt_mul_of_pos_right hz' hr
  obtain ⟨l, hl⟩ := hf (h ∘ (· * (r : ℂ))) fun z hz hz' =>
    (hall z hz hz').comp (f := (· * (r : ℂ))) (regAt_id.mul regAt_const)
  have ht : Tendsto (· / (r : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, eventually_mem_nhdsWithin.mono fun _ hz => div_ne_zero hz hr'⟩
    simpa only [zero_div, id_eq] using
      (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (id : ℂ → ℂ) (𝓝[≠] 0) (𝓝 0)).div_const (r : ℂ)
  refine ⟨l, (hl.comp ht).congr ?_⟩
  simp [Function.comp, div_mul_cancel₀ _ hr']

-- As Two/Jac.curve_chart
private theorem centered {x : X} (h : HasDim x 1) :
    ∃ e : Chart ℂ X, 0 ∈ e.source ∧ e 0 = x := by
  obtain ⟨c, hx⟩ := h
  let L : Cn 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique _ _ _
  let c' := c.trans (Chart.ofCLE L)
  have hx' : x ∈ c'.source := ⟨hx, trivial⟩
  let s : Chart ℂ ℂ := RegChart.ofHomeomorph (Homeomorph.addLeft (c' x))
    (fun _ => regAt_const.add regAt_id) (fun _ => regAt_const.add regAt_id)
  have hs : s 0 = c' x := add_zero _
  refine ⟨s.trans c'.symm, ⟨trivial, ?_⟩, ?_⟩
  · change s 0 ∈ c'.target
    exact hs.symm ▸ c'.map_source hx'
  · rw [RegChart.coe_trans, Function.comp_apply, hs, c'.left_inv hx']
private theorem removable [CManifold X] {h : ℂ → X}
    (hc : Tendsto h (𝓝[≠] 0) (𝓝 (h 0))) (hh : ∀ᶠ z in 𝓝[≠] 0, HolAt h z) :
    HolAt h 0 := by
  have hc' : ContinuousAt h 0 := continuousAt_iff_punctured_nhds.mpr hc
  obtain ⟨e, he⟩ := hasDim_cdim (h 0)
  apply (e.regAt_postcomp_iff le_rfl (hc'.eventually (e.open_source.eventually_mem he))).mp
  apply holAt_iff.mpr
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (((e.regAt he).continuousAt).comp hc')
  filter_upwards [hh, hc.eventually (e.open_source.eventually_mem he)] with z hz hz'
  exact (holAt_iff.mp ((e.regAt hz').comp hz)).differentiableAt
private theorem extends_over_points [Nonempty U] (f : U → CP ι)
    (hf : ∀ u, HolAt f u) (test : LimitTest f)
    (j : U → X) (hj : ∀ u, HolIsoAt j u) (inj : Function.Injective j)
    (charts : ∀ x : X, ∃ e : Chart ℂ X, 0 ∈ e.source ∧ e 0 = x ∧
      ∀ᶠ z in 𝓝[≠] 0, e z ∈ Set.range j) :
    ∃ g : X → CP ι, (∀ x, HolAt g x) ∧ ∀ u, g (j u) = f u := by
  choose e he he0 he' using charts
  let q := Function.invFun j
  have hq : Function.LeftInverse q j := Function.leftInverse_invFun inj
  have hq' (u) : HolAt q (j u) := ((hj u).symm (r := q) (Eventually.of_forall hq)).holAt
  have hlim (x : X) : ∃ l, Tendsto ((f ∘ q) ∘ e x) (𝓝[≠] 0) (𝓝 l) := by
    apply test.germ (q ∘ e x)
    filter_upwards [he' x, (((e x).regAt (he x)).eventually.filter_mono nhdsWithin_le_nhds)]
      with z hz hol
    obtain ⟨u, hu⟩ := hz
    have : HolAt q (e x z) := hu ▸ hq' u
    exact this.comp hol
  choose g hg using hlim
  have ag (u) : g (j u) = f u := by
    have ht := ((e (j u)).regAt (he _)).continuousAt.tendsto
    rw [he0] at ht
    have heq := tendsto_nhds_unique (hg (j u))
      ((((hf _).comp (hq' u)).continuousAt.tendsto.comp ht).mono_left nhdsWithin_le_nhds)
    rwa [Function.comp_apply, hq u] at heq
  have gj (u) : HolAt g (j u) :=
    (hj u).regAt_comp_iff.mp ((hf _).congr (Eventually.of_forall fun v => (ag v).symm))
  refine ⟨g, fun x => ?_, ag⟩
  rw [← he0 x]
  apply ((e x).regAt_comp_iff le_rfl (he x)).mp
  apply removable
  · rw [Function.comp_apply, he0]
    refine (hg x).congr' ?_
    filter_upwards [he' x] with z hz
    obtain ⟨u, hu⟩ := hz
    simp [← hu, hq u, ag]
  · filter_upwards [he' x, (((e x).regAt (he x)).eventually.filter_mono nhdsWithin_le_nhds)]
      with z hz hol
    obtain ⟨u, hu⟩ := hz
    have : HolAt g (e x z) := hu ▸ gj u
    exact this.comp hol
private theorem extends_dense [Nonempty U] (f : U → CP ι)
    (hf : ∀ u, HolAt f u) (test : LimitTest f)
    (j : U → X) (hj : ∀ u, HolIsoAt j u) (inj : Function.Injective j)
    (dense : DenseRange j) (dim : PureDim U 1) [CManifold X]
    (localEq : ∀ x : X, ∃ a : X → ℂ, HolAt a x ∧ ∀ᶠ y in 𝓝 x,
      y ∈ Set.range j ↔ a y ≠ 0) :
    ∃ g : X → CP ι, (∀ x, HolAt g x) ∧ ∀ u, g (j u) = f u := by
  apply extends_over_points f hf test j hj inj
  intro x
  have hd := hasDim_cdim x
  have hfreq := mem_closure_iff_frequently.mp (dense x)
  have hone : cdim x = 1 := by
    obtain ⟨-, ⟨u, rfl⟩, h⟩ := (hfreq.and_eventually hd.eventually).exists
    exact h.unique ((hj u).hasDim_iff.mp (dim u))
  rw [hone] at hd
  obtain ⟨e, he, rfl⟩ := centered hd
  refine ⟨e, he, rfl, ?_⟩
  obtain ⟨a, ha, heq⟩ := localEq (e 0)
  have hol := holAt_iff.mp (ha.comp (e.regAt he))
  rw [← e.map_nhds_eq he, frequently_map] at hfreq
  rw [← e.map_nhds_eq he, eventually_map] at heq
  rcases hol.eventually_eq_zero_or_eventually_ne_zero with h|h
  · obtain ⟨z, hz, heq, hz'⟩ := (hfreq.and_eventually (heq.and h)).exists
    exact (heq.mp hz hz').elim
  · filter_upwards [heq.filter_mono nhdsWithin_le_nhds, h] with z heq hz using heq.mpr hz

end extension

theorem holRel {S : Scheme.{0}} (s : S.pt ℂ) (x : CP ι) : HolAt (PSpace.relPtLift s) x := by
  refine regAt_subtype.mpr (Scheme.pt.regAt_prod_iff.mpr ⟨?_, ?_⟩)
  · exact regAt_const.congr (Eventually.of_forall fun y => (PSpace.relPtLift s y).property.symm)
  · exact regAt_id.congr (Eventually.of_forall fun y => (PSpace.relPt_lift s y).symm)

theorem openRange {U Y S : Scheme.{0}} {π : U ⟶ S} {ρ : Y ⟶ S} {s : S.pt ℂ}
    (j : U ⟶ Y) [IsOpenImmersion j] (w : j ≫ ρ = π) (x : ρ.An s) :
    x ∈ Set.range (j.an w) ↔ x.1.support ∈ Set.range j := by
  rw [← Scheme.pt.mem_range_pt_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩; exact ⟨u.1, rfl⟩
  · rintro ⟨u, hu⟩
    exact ⟨⟨u, by rw [← w, Scheme.pt.pt_comp, hu]; exact x.2⟩, Subtype.ext hu⟩

abbrev base := Sp.pt (RingHom.id ℂ)

theorem curve [Resolution] [AlgebraizeMap]
    {U : Scheme.{0}} [IsAffine U] (π : U ⟶ Sp ℂ) [Smooth π] [Nonempty (π.An base)]
    (dim : PureDim (π.An base) 1) (f : π.An base → CP ι)
    (hf : ∀ x, HolAt f x) (test : LimitTest f) :
    ∃ F : U ⟶ PSpace ι, ∀ x : π.An base, F.pt x.1 = f x := by
  obtain ⟨M, hM, I, hI, p, i, -, he⟩ := Resolution.compactifyAffine π inferInstance
  have inj : Function.Injective (M.j.an M.over (s := base)) :=
    fun _ _ h => Subtype.ext (M.j.pt_injective (congrArg Subtype.val h))
  have dense : DenseRange (M.j.an M.over (s := base)) :=
    (M.snc.dense_an base).mono fun x hx =>
      (openRange M.j M.over x).mpr ((M.range _).mpr hx)
  have localEq (x : M.π.An base) : ∃ a : M.π.An base → ℂ, HolAt a x ∧
      ∀ᶠ y in 𝓝 x, y ∈ Set.range (M.j.an M.over) ↔ a y ≠ 0 := by
    have hh : HolAt (fun y => p.pt y.1) x :=
      (p.regAt_pt _).comp regAt_subtype_val
    obtain ⟨v, hv, hv'⟩ := CP.regAt_iff_exists_rep.mp hh
    refine ⟨_, regAt_pi.mp hv i, ?_⟩
    filter_upwards [hv'] with y hy
    rw [openRange, ← he, ← Scheme.pt.support_pt, ← PSpace.inChart_iff,
      hy.inChart_iff, isUnit_iff_ne_zero]
  obtain ⟨g, hg, hag⟩ := extends_dense f hf test _ (M.j.holIsoAt_an M.over) inj dense dim localEq
  have := IsProjective.isQuasiProjective (PSpace.rel ι (Sp ℂ)).π
  obtain ⟨h, w, hh⟩ := AlgebraizeMap.exists_complex (PSpace.relPtLift base ∘ g)
    (fun x => (holRel base _).comp (hg x))
  refine ⟨M.j ≫ h ≫ PSpace.relSnd _ _, fun x => ?_⟩
  rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp]
  change PSpace.relPt (h.an w (M.j.an M.over x)) = _
  rw [hh, Function.comp_apply, PSpace.relPt_lift, hag]

/-! ## Section evaluations -/

variable {X Y : Scheme.{0}}

abbrev raw (X : Scheme.{0}) := X.toSpecΓ.spCoord

theorem raw_app (f : X ⟶ Y) (a : Γ(Y, ⊤)) :
    raw X (f.appTop a) = f.rawMap (raw Y a) := by
  funext x
  rw [Scheme.Hom.rawMap_apply, Scheme.Hom.spCoord_toSpecΓ, Scheme.Hom.spCoord_toSpecΓ]
  exact (f.mapOs_germOs ⊤ x trivial a).symm

def val (x : X.pt ℂ) : Γ(X, ⊤) →+* ℂ :=
  x.eval.comp (raw X)

theorem val_hol (a : Γ(X, ⊤)) (x : X.pt ℂ) : HolAt (fun y => val y a) x :=
  Scheme.pt.regAt_eval (X.toSpecΓ.regAt_spCoord a _)

theorem val_app (f : X ⟶ Y) (x : X.pt ℂ) (a : Γ(Y, ⊤)) :
    val x (f.appTop a) = val (f.pt x) a := by
  simp only [val, RingHom.comp_apply, raw_app, Scheme.pt.eval_pt]

variable {k : Type} [Field k]

def scalar (π : X ⟶ Sp k) : k →+* Γ(X, ⊤) :=
  π.appTop.hom.comp Sp.global.toRingHom

theorem val_scalar {π : X ⟶ Sp k} {σ : k →+* ℂ} (x : π.An (Sp.pt σ)) (c : k) :
    val x.1 (scalar π c) = σ c := by
  have he : raw (Sp k) (Sp.global c) = Sp.raw c := by
    funext y
    rw [Scheme.Hom.spCoord_toSpecΓ, Sp.raw_eq_germ]
  change val x.1 (π.appTop (Sp.global c)) = _
  rw [val_app, x.2, val, RingHom.comp_apply, he, Sp.eval_raw, Sp.toRingHom_pt]

def evalC {π : X ⟶ Sp ℂ} (x : π.An base) :
    letI := (scalar π).toAlgebra; Γ(X, ⊤) →ₐ[ℂ] ℂ :=
  letI := (scalar π).toAlgebra
  { val x.1 with commutes' := val_scalar x }

open PSpace

private theorem common [IsAffine X] {a : ι → X.Raw} (x : X)
    (ha : ∀ i, X.RegAt x (a i)) :
    ∃ (b : Γ(X, ⊤)) (c : ι → Γ(X, ⊤)), IsUnit (raw X b x) ∧
      ∀ i, ∀ᶠ z in 𝓝 x, raw X (c i) z = raw X b z * a i z := by
  have h := isAffineOpen_top X
  let := (X.germOs ⊤ x trivial).toAlgebra
  let M := (h.primeIdealOf ⟨x, trivial⟩).asIdeal.primeCompl
  have : IsLocalization M (X.Os x) := h.isLocalization_stalk ⟨x, trivial⟩
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite M (fun i => a i x)
  choose c hc using hb
  refine ⟨b, c, ?_, fun i => ?_⟩
  · rw [Scheme.Hom.spCoord_toSpecΓ]; exact IsLocalization.map_units (X.Os x) b
  · apply (X.toSpecΓ.regAt_spCoord _ x).eventuallyEq
      ((X.toSpecΓ.regAt_spCoord b x).mul (ha i))
    rw [Pi.mul_apply, Scheme.Hom.spCoord_toSpecΓ, Scheme.Hom.spCoord_toSpecΓ]
    exact hc i

theorem exists_rep_val [IsAffine X] (F : X ⟶ PSpace ι) (x : X.pt ℂ) :
    ∃ c : ι → Γ(X, ⊤), ∀ᶠ y in 𝓝 x, Rep (F.pt y) (fun i => val y (c i)) := by
  obtain ⟨i, hi⟩ := exists_inChart (F.pt x)
  let a := fun j => F.rawMap ((PSpace ι).rawOf _ (ratio i j))
  have ha (j) : X.RegAt x.support (a j) := by
    have h := inChart_iff.mp hi
    rw [Scheme.pt.support_pt] at h
    exact Scheme.RegAt.map _ _ ((PSpace ι).regOn_rawOf _ _ _ h)
  obtain ⟨b, c, hu, he⟩ := common _ ha
  refine ⟨c, ?_⟩
  have hne : val x b ≠ 0 := (hu.map x.evalOs).ne_zero
  filter_upwards [Scheme.pt.continuous_support.continuousAt.eventually (eventually_all.mpr he),
    (val_hol b x).continuousAt.eventually_ne hne,
    F.continuous_pt.continuousAt.eventually (CP.eventually_inChart hi)] with y hy hb hi
  have he : (fun j => val y (c j)) = val y b • normVec i (F.pt y) := by
    funext j
    rw [Pi.smul_apply, hi.normVec_eq_eval, Scheme.pt.eval_pt]
    change y.evalOs (raw X (c j) y.support) = _
    rw [hy, map_mul]; rfl
  rw [he]
  exact CP.rep_smul hi.rep hb

/-- Represent f near x along a closed curve. -/
theorem along_curve [Resolution] [AlgebraizeMap] [IsAffine X]
    (π : X ⟶ Sp ℂ) (f : π.An base → CP ι)
    (hf : ∀ u, HolAt f u) (test : LimitTest f) (x : π.An base)
    (j : Y ⟶ X) [IsClosedImmersion j] [Smooth (j ≫ π)]
    (dim : PureDim ((j ≫ π).An base) 1) (hx : x ∈ Set.range (j.an rfl)) :
    ∃ c : ι → Γ(X, ⊤), ∀ᶠ y in 𝓝 x, y ∈ Set.range (j.an rfl) →
      Rep (f y) (fun i => val y.1 (c i)) := by
  obtain ⟨a, rfl⟩ := hx
  have : Nonempty ((j ≫ π).An base) := ⟨a⟩
  obtain ⟨hY, surj⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine j
  obtain ⟨F, hF⟩ := curve (j ≫ π) dim (f ∘ j.an rfl)
    (fun z => (hf _).comp (j.regAt_an rfl z)) (test.comp (j.regAt_an rfl))
  obtain ⟨b, hb⟩ := exists_rep_val F a.1
  choose c hc using fun i => surj (b i)
  have h : ∀ᶠ z in 𝓝 a, Rep (f (j.an rfl z)) (fun i => val (j.an rfl z).1 (c i)) := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually hb] with z hz
    rw [hF z] at hz
    simp_rw [← hc, val_app] at hz
    exact hz
  refine ⟨c, eventually_nhdsWithin_iff.mp ?_⟩
  rw [← (j.isEmbedding_an (π' := π) rfl).map_nhds_eq]
  exact h

/-! ## Lines in étale charts -/

variable {d : Type}
open CategoryTheory.Limits
open scoped AlgebraicGeometry

abbrev Aff (d : Type) := 𝔸(d; Sp ℂ)
abbrev aff (d : Type) := 𝔸(d; Sp ℂ) ↘ Sp ℂ

theorem val_coord (x : (Aff d).pt ℂ) (i : d) :
    val x (AffineSpace.coord _ i) = AffineSpace.ptCoord x i := by
  have e : raw (Aff d) (AffineSpace.coord _ i) = AffineSpace.raw _ i := by
    funext z
    rw [Scheme.Hom.spCoord_toSpecΓ, AffineSpace.raw_apply]
  rw [val, RingHom.comp_apply, e, AffineSpace.eval_raw]
private theorem line (p v : d → ℂ) (hv : v ≠ 0) :
    ∃ (L : Aff Unit ⟶ Aff d) (w : L ≫ aff d = aff Unit), IsClosedImmersion L ∧
      ∀ x : (aff d).An base, ∀ t : ℂ, AffineSpace.ptCoord x.1 = p + t • v →
        x ∈ Set.range (L.an w) := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  let c (j : d) : Γ(Aff Unit, ⊤) :=
    scalar (aff Unit) (p j) + (AffineSpace.coord _ () - scalar (aff Unit) (p i)) *
      scalar (aff Unit) (v j / v i)
  let L := AffineSpace.homOfVector (aff Unit) c
  have w : L ≫ aff d = aff Unit := AffineSpace.homOfVector_over ..
  refine ⟨L, w, ?_, ?_⟩
  · let R : Aff d ⟶ Aff Unit := AffineSpace.reindex (fun _ => i) _
    have hR : L ≫ R = 𝟙 _ := by
      apply AffineSpace.hom_ext
      · rw [Category.assoc, AffineSpace.reindex_over, w, Category.id_comp]
      · rintro ⟨⟩
        rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply,
          AffineSpace.reindex_appTop_coord, AffineSpace.homOfVector_appTop_coord]
        simp [c, div_self hi]
    have : IsClosedImmersion (L ≫ R) := by rw [hR]; infer_instance
    exact IsClosedImmersion.of_comp L R
  · intro x t hx
    let y : (aff Unit).An base := ⟨AffineSpace.pt base (fun _ => p i + t * v i),
      AffineSpace.pt_over ..⟩
    refine ⟨y, Subtype.ext (AffineSpace.pt_ext ((L.an w y).2.trans x.2.symm) fun j => ?_)⟩
    have ey : AffineSpace.ptCoord y.1 () = p i + t * v i :=
      congrFun (AffineSpace.ptCoord_pt ..) ()
    change AffineSpace.ptCoord (L.pt y.1) j = _
    rw [hx, ← val_coord, ← val_app, AffineSpace.homOfVector_appTop_coord]
    simp only [c, map_add, map_mul, map_sub, val_coord, val_scalar (σ := RingHom.id ℂ) y,
      RingHom.id_apply, ey, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

def pos {π : X ⟶ Sp ℂ} (q : X ⟶ Aff d) (x : π.An base) : d → ℂ :=
  AffineSpace.ptCoord (q.pt x.1)

theorem radial_rep [Resolution] [AlgebraizeMap] [IsAffine X]
    (π : X ⟶ Sp ℂ) (f : π.An base → CP ι)
    (hf : ∀ u, HolAt f u) (test : LimitTest f) (x : π.An base)
    (q : X ⟶ Aff d) [Etale q] (over : q ≫ aff d = π)
    (v : d → ℂ) (hv : v ≠ 0) :
    ∃ c : ι → Γ(X, ⊤), ∀ᶠ y in 𝓝 x, ∀ t : ℂ,
      pos q y = pos q x + t • v → Rep (f y) (fun i => val y.1 (c i)) := by
  obtain ⟨L, w, hL, hl⟩ := line (pos q x) v hv
  let j := pullback.fst q L
  let p := pullback.snd q L
  have wp : p ≫ aff Unit = j ≫ π := by
    rw [← w, ← Category.assoc, ← pullback.condition, Category.assoc, over]
  have : Smooth (j ≫ π) := by rw [← wp]; infer_instance
  have hd : PureDim ((j ≫ π).An base) 1 := by
    have hu : PureDim ((aff Unit).An base) 1 := by
      intro z
      apply ((AffineSpace.anChart Unit base).hasDim_iff (show z ∈ _ from trivial)).mp
      simpa using pureDim_model _ ((AffineSpace.anChart Unit base) z)
    exact fun z => (p.holIsoAt_an wp z).hasDim_iff.mpr (hu _)
  have hr (y : π.An base) (t : ℂ) (hy : pos q y = pos q x + t • v) :
      y ∈ Set.range (j.an rfl) := by
    obtain ⟨z, hz⟩ := hl (q.an over y) t hy
    have h : (y.1, z.1) ∈ Set.range (fun a => (j.pt a, p.pt a)) := by
      rw [(IsPullback.of_hasPullback q L).range_pt]
      exact congrArg Subtype.val hz.symm
    obtain ⟨a, ha⟩ := h
    have he : j.pt a = y.1 := congrArg Prod.fst ha
    exact ⟨⟨a, by rw [Scheme.pt.pt_comp, he]; exact y.2⟩, Subtype.ext he⟩
  obtain ⟨c, hc⟩ := along_curve π f hf test x j hd (hr x 0 (by simp))
  exact ⟨c, hc.mono fun y h t hy => h (hr y t hy)⟩

omit [Finite ι] in
theorem rep_of_collinear {x : CP ι} {v w : ι → ℂ}
    (h : Rep x v) (hw : w ≠ 0) (hc : Collinear v w) : Rep x w := by
  obtain ⟨y, hy⟩ := (CP.unimod_iff_ne_zero.mpr hw).exists_pt
  exact ((h.eq_iff_cross hy).mpr hc).symm ▸ hy

variable [Fintype d]

private theorem centered_pos (π : X ⟶ Sp ℂ) (x : π.An base)
    (q : X ⟶ Aff d) [Etale q] (over : q ≫ aff d = π) :
    ∃ ψ : (d → ℂ) → π.An base, HolIsoAt ψ 0 ∧ ψ 0 = x ∧
      ∀ᶠ z in 𝓝 0, pos q (ψ z) = pos q x + z := by
  have h : HolIsoAt (pos q) x := by
    change HolIsoAt ((AffineSpace.anChart d base) ∘ q.an over) x
    exact ((AffineSpace.anChart d base).holIsoAt (x := q.an over x) (by trivial)).comp
      (q.holIsoAt_an over x)
  obtain ⟨r, hr, hl, hr'⟩ := h.exists_symm
  let T := Homeomorph.addLeft (pos q x)
  have ht : HolIsoAt T 0 :=
    .ofHomeomorph T (regAt_const.add regAt_id) (regAt_const.add regAt_id)
  have e : T 0 = pos q x := add_zero _
  rw [← e] at hr hr'
  exact ⟨r ∘ T, hr.comp ht, by rw [Function.comp_apply, e]; exact hl.self_of_nhds,
    ht.holAt.continuousAt.eventually hr'⟩

/-- Rational locally somewhere, in terms of a given countable spanning family of
tuples of sections. -/
theorem complex [Resolution] [AlgebraizeMap] [IsAffine X]
    (π : X ⟶ Sp ℂ) (x : π.An base)
    (q : X ⟶ Aff d) [Etale q] (over : q ≫ aff d = π)
    (f : π.An base → CP ι) (hf : ∀ x, HolAt f x) (test : LimitTest f)
    {α : Type} [Countable α] (u : α → ι → Γ(X, ⊤))
    (span : letI := (scalar π).toAlgebra; ∀ g, g ∈ Submodule.span ℂ (Set.range u)) :
    ∃ (n : ℕ) (w : Fin n → α) (c : Fin n → ℂ) (x' : π.An base),
      ∀ᶠ y in 𝓝 x', Rep (f y) (fun i => ∑ j, c j * val y.1 (u (w j) i)) := by
  obtain ⟨ψ, hψ, hψ0, hp⟩ := centered_pos π x q over
  let := (scalar π).toAlgebra
  let ev := fun z => evalC (ψ z)
  have hmap : map ψ (𝓝 0) = 𝓝 x := by rw [hψ.map_nhds_eq, hψ0]
  have he (a : Γ(X, ⊤)) : AnalyticAt ℂ (fun z => ev z a) 0 :=
    holAt_iff.mp ((val_hol a _).comp (regAt_subtype_val.comp hψ.holAt))
  let Xc := fun i => q.appTop (AffineSpace.coord _ i) - scalar π (pos q x i)
  have hX : ∀ᶠ z in 𝓝 0, ∀ i, ev z (Xc i) = z i := by
    filter_upwards [hp] with z hz
    intro i
    change val (ψ z).1 (_ - _) = _
    rw [map_sub, val_app, val_coord, val_scalar (σ := RingHom.id ℂ) (ψ z)]
    change pos q (ψ z) i - pos q x i = z i
    rw [hz, Pi.add_apply, add_sub_cancel_left]
  obtain ⟨p, hol, rep⟩ := CP.regAt_iff_exists_rep.mp ((hf _).comp hψ.holAt)
  have test' (v : d → ℂ) : ∃ g : ι → Γ(X, ⊤), Works p (radial v) (eval ev g) := by
    have hex : ∃ g, ∀ᶠ z in radial v, Rep (f (ψ z)) (eval ev g z) := by
      by_cases hv : v = 0
      · subst v
        refine ⟨fun i => algebraMap ℂ _ (p 0 i), eventually_map.mpr
          (Eventually.of_forall fun t => ?_)⟩
        rw [smul_zero, show eval ev (fun i => algebraMap ℂ _ (p 0 i)) 0 = p 0 from
          funext fun i => (ev 0).commutes _]
        exact rep.self_of_nhds
      obtain ⟨g, hg⟩ := radial_rep π f hf test x q over v hv
      rw [← hmap, eventually_map] at hg
      have hall := eventually_map.mp ((hg.and hp).filter_mono (radial_le v))
      exact ⟨g, eventually_map.mpr (hall.mono fun t h => h.1 t h.2)⟩
    obtain ⟨g, hg⟩ := hex
    have : (radial v).NeBot := by unfold radial; infer_instance
    refine ⟨g, ?_, (hg.mono fun z hz => CP.rep_ne_zero hz).frequently⟩
    filter_upwards [hg, rep.filter_mono (radial_le v)] with z hz hr using hr.cross hz
  obtain ⟨g, hcol, hne⟩ :=
    works_of_radial ev p he (fun i => holAt_iff.mp (regAt_pi.mp hol i)) Xc hX u span test'
  let G := fun y : π.An base => fun i => evalC y (g i)
  have hrep : ∀ᶠ y in 𝓝 x, G y ≠ 0 → Rep (f y) (G y) := by
    rw [← hmap, eventually_map]
    filter_upwards [rep, hcol] with z hr hc hz using rep_of_collinear hr hz hc
  have hne' : ∃ᶠ y in 𝓝 x, G y ≠ 0 := by
    rw [← hmap, frequently_map]
    exact hne
  obtain ⟨y, hy, hr⟩ := (hne'.and_eventually hrep.eventually_nhds).exists
  have cont : ContinuousAt G y := continuousAt_pi.mpr fun i =>
    (val_hol (g i) _).continuousAt.comp continuous_subtype_val.continuousAt
  obtain ⟨n, w, c, e⟩ := repr u (span g)
  refine ⟨n, w, c, y, ?_⟩
  filter_upwards [hr, cont.eventually_ne hy] with z hz hz'
  have r := hz hz'
  unfold G at r
  rw [e] at r
  simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul] at r
  exact r

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Borel
