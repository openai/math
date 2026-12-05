module

public import OAI.Yamabe.Degree.CokernelSpanning
public import OAI.Yamabe.Degree.EquivariantBumps
public import OAI.Yamabe.Degree.SpanningFamily
public import OAI.Yamabe.Degree.RegularPerturbations
import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Degree.Deformation

namespace OAI

/-!
# Transverse paths

We now put together equivariant perturbations, sliced Sard,
and persistence of isolated solution sets and orientations.

`LocallySmoothFamily` describes a smooth family germ suitable for building links.
We use it first locally to produce a path to a transverse representative.
Next we deform an arbitrary path fibrewise, using an additive
perturbation spanning the cokernels uniformly in time, rescaled at the
ends to keep them fixed. When both ends are transverse, a sufficiently
small generic parameter makes the path transverse (jointly in time and
space).
-/

set_option autoImplicit false

noncomputable section

open Function Set Filter
open scoped Topology ContDiff

namespace Yamabe.Degree
open Yamabe.Gauge Yamabe.Manifolds

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {a : AffineAction G X} {b : SmoothRepresentation G Y}

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

open Transversality
local notation "time" => Icc (0 : ℝ) 1

/-- Smooth family germ for building paths. -/
private structure LocallySmoothFamily (b : SmoothRepresentation G Y) (c : P → DegreeData a Y)
    (p : P) : Prop where
  fam : ∀ᶠ q in 𝓝 p, OrientedFamilyAt a b (fun r => (c r).f) (fun r => (c r).isolatedSet) (fun r => (c r).orientation) q
  sm : ∀ x ∈ (c p).isolatedSet, ∀ᶠ w in 𝓝 (p, x), ContDiffAt ℝ ∞ (uncurry (fun r => (c r).f)) w

section

variable {c : P → DegreeData a Y} {p : P}
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

omit [CompleteSpace X] [FiniteDimensional ℝ P] in
private theorem LocallySmoothFamily.atPt (h : LocallySmoothFamily b c p) :
    OrientedFamilyAt a b (fun r => (c r).f) (fun r => (c r).isolatedSet) (fun r => (c r).orientation) p :=
  h.fam.self_of_nhds

omit [FiniteDimensional ℝ P] [CompleteSpace X] in
private theorem LocallySmoothFamily.comp {q : Q} {g : Q → P}
    (h : LocallySmoothFamily b c (g q)) (hg : ContDiff ℝ ∞ g) :
    LocallySmoothFamily b (fun r => c (g r)) q := by
  constructor
  · filter_upwards [hg.continuous.continuousAt.eventually h.fam] with r hr
    exact hr.comp hg.continuous
  · intro x hx
    have sc : ContDiff ℝ ∞ (fun w : Q × X => (g w.1, w.2)) :=
      (hg.comp contDiff_fst).prodMk contDiff_snd
    filter_upwards [(sc.continuous.tendsto (q, x)).eventually (h.sm x hx)]
      with w hw using hw.comp w sc.contDiffAt

omit [CompleteSpace X] [FiniteDimensional ℝ P] in
/-- Readiness at a parameter extends to nearby parameters. For joint
smoothness on a moving cluster, first argue on quotient neighborhoods
and then transfer to all representatives. -/
private theorem LocallySmoothFamily.near (h : LocallySmoothFamily b c p) :
    ∀ᶠ q in 𝓝 p, LocallySmoothFamily b c q := by
  let F := uncurry (fun q => (c q).f)
  have localSm : ∀ᶠ q in 𝓝 p, ∀ x ∈ (c q).isolatedSet, ∃ g,
      ∀ᶠ w in 𝓝 (q, a.act g x), ContDiffAt ℝ ∞ F w :=
    h.atPt.upper.eventually_exists_rep
      (r := fun q y => ∀ᶠ w in 𝓝 (q, y), ContDiffAt ℝ ∞ F w)
      (fun x hx => (h.sm x hx).eventually_nhds)
  filter_upwards [localSm, h.fam.eventually_nhds] with q hq fam
  refine ⟨fam, fun x hx => ?_⟩
  obtain ⟨g, sm⟩ := hq x hx
  let A := Prod.map (@id P) (a.act g)
  have hA : ContDiff ℝ ∞ A :=
    contDiff_fst.prodMk (((a.lin g).contDiff.comp contDiff_snd).add contDiff_const)
  have eq : F =ᶠ[𝓝 (q, x)] (b.lin g).symm ∘ F ∘ A := by
    filter_upwards [continuousAt_fst.eventually fam] with ⟨r, y⟩ hr
    simpa [A, F] using congrArg (b.lin g).symm (hr.equiv g y).symm
  filter_upwards [(hA.continuous.tendsto (q, x)).eventually sm, eq.eventuallyEq_nhds] with w hw ew
  exact ((b.lin g).symm.contDiff.comp_contDiffAt w (hw.comp w hA.contDiffAt)).congr_of_eventuallyEq ew

end

omit [CompleteSpace X] in
private theorem to_path {c : ℝ → DegreeData a Y} (h : ∀ t ∈ time, LocallySmoothFamily b c t) :
    SmoothPath a b (fun r => (c r).f) (fun r => (c r).isolatedSet) (fun r => (c r).orientation) :=
  ⟨fun t ht => (h t ht).fam, fun t ht => (h t ht).sm⟩

omit [FiniteDimensional ℝ P] [CompleteSpace X] in
private theorem LocallySmoothFamily.link {c : P → DegreeData a Y} (h : LocallySmoothFamily b c 0) :
    ∀ᶠ p in 𝓝 0, HomotopicData a b (c 0) (c p) := by
  have reg : ∀ᶠ p in 𝓝 (0 : P), ∀ t ∈ time, LocallySmoothFamily b c (t • p) := by
    apply (UpperCompact.const 0 isCompact_Icc).eventually_forall
    intro t _
    exact (continuousAt_snd.smul continuousAt_fst).eventually (by simpa using h.near)
  filter_upwards [reg] with p hp
  exact ⟨fun t => c (t • p), by simp, by simp, to_path fun t ht =>
    (hp t ht).comp (g := fun t : ℝ => t • p) (q := t) (contDiff_id.smul contDiff_const)⟩

public theorem HomotopicData.mk_exists_regular (d : DegreeData a Y)
    (hd : OrientedEquation a b d.f d.isolatedSet d.orientation) :
    ∃ e, HomotopicData a b d e ∧ RegularZero e.f e.isolatedSet := by
  obtain ⟨f, k, o⟩ := d
  change OrientedEquation a b f k o at hd
  -- A jointly transverse perturbation gives a ready family by persistence.
  obtain ⟨n, F, rfl, equiv, sm, surj⟩ := hd.exists_joint
  obtain ⟨K, rfl, fam⟩ := hd.deform (Eventually.of_forall equiv)
    (fun x hx => (sm x hx).mono fun w hw => SmoothFamilyAt.of_contDiffAt hw)
  let c p : DegreeData a Y := ⟨F p, K p, reorient o (F p)⟩
  have h : LocallySmoothFamily b c 0 := ⟨fam, sm⟩
  have := residual_neBot (0 : Fin n → ℝ)
  -- For a small generic parameter, the straight line gives the desired link.
  obtain ⟨p, link, reg⟩ := ((h.link.filter_mono inf_le_left).and
    (family_transverse fam sm surj)).exists
  refine ⟨c p, ?_, reg⟩
  simpa only [c, reorient_self] using link

omit [CompleteSpace Y] in
/-- If a smooth pullback of the equation is transverse, so is the equation itself. -/
private theorem along {E Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Z → Y} {z : Z}
    (g : E → Z) (x : E) (he : g x = z) (hg : ContDiff ℝ ∞ g)
    (hf : ContDiffAt ℝ ∞ f z)
    (hs : Surjective (fderiv ℝ (f ∘ g) x)) :
    Surjective (fderiv ℝ f z) := by
  subst z
  rw [fderiv_comp x (hf.differentiableAt (by simp)) (hg.differentiable (by simp) x)] at hs
  intro y
  obtain ⟨v, hv⟩ := hs y
  exact ⟨_, hv⟩

/-- Transversality in each time slice when parameter directions are included. -/
private def Joint (c : P × ℝ → DegreeData a Y) : Prop :=
  ∀ t ∈ time, ∀ x ∈ (c (0, t)).isolatedSet,
    Surjective (fderiv ℝ (fun w : P × X => (c (w.1, t)).f w.2) (0, x))

private theorem regular_path {c : P × ℝ → DegreeData a Y}
    (h : ∀ t ∈ time, LocallySmoothFamily b c (0, t)) (s : Joint c) :
    ∃ p : P,
      SmoothPath a b (fun t => (c (p, t)).f) (fun t => (c (p, t)).isolatedSet) (fun t => (c (p, t)).orientation) ∧
      ∀ t ∈ time, ∀ x ∈ (c (p, t)).isolatedSet,
        Surjective (fderiv ℝ (uncurry (fun v => (c (p, v)).f)) (t, x)) := by
  let K p := {z : ℝ × X | z.1 ∈ time ∧ z.2 ∈ (c (p, z.1)).isolatedSet}
  let F p := uncurry (fun t => (c (p, t)).f)
  have u : UpperCompact (fun _ : P => time) 0 := .const _ isCompact_Icc
  have ready : ∀ᶠ p in 𝓝 0, ∀ t ∈ time, LocallySmoothFamily b c (p, t) :=
    u.eventually_forall (fun t ht => (h t ht).near)
  -- Compactness over time and upper semicontinuity as parameters move.
  have upper : UpperCompact (fun p => Prod.map id a.orbitProjection '' K p) 0 := by
    have u' : UpperCompact (fun p : P => Prod.mk p '' time) 0 :=
      u.image (fun _ _ => continuousAt_id)
    let g := fun z => Prod.mk z.2 '' (a.orbitProjection '' (c z).isolatedSet)
    have upper' := u'.bind (g := g) (by
      rintro _ ⟨t, ht, rfl⟩
      exact (h t ht).atPt.upper.image (fun _ _ =>
        continuousAt_fst.snd.prodMk_nhds continuousAt_snd))
    refine upper'.congr (Eventually.of_forall fun p => ?_)
    ext w
    constructor
    · intro hw
      obtain ⟨_, hw⟩ := mem_iUnion.mp hw
      obtain ⟨⟨t, ht, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩ := mem_iUnion.mp hw
      exact ⟨(t, x), ⟨ht, hx⟩, rfl⟩
    · rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
      exact mem_iUnion₂.mpr ⟨_, ⟨t, ht, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
  have sm : ∀ z ∈ K 0, ∀ᶠ w in 𝓝 (0, z), ContDiffAt ℝ ∞ (uncurry F) w := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have rr : ContDiff ℝ ∞ (fun w : P × ℝ × X => ((w.1, w.2.1), w.2.2)) :=
      (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
    filter_upwards [(rr.continuous.tendsto (0, t, x)).eventually ((h t ht).sm x hx)]
      with w hw using hw.comp w rr.contDiffAt
  have reg : ∀ᶠ p in 𝓝 0 ⊓ residual P, RegularZero (F p) (K p) := by
    apply transverse_param (b := b) (h 0 (by simp)).atPt.aGood upper _ _ _ sm
    · intro z hz
      exact ((h _ hz.1).atPt.soundAt hz.2).fredholm
    · rintro ⟨t, x⟩ hz
      exact along (fun w : P × X => (w.1, t, w.2)) (0, x) rfl
        (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
        (sm _ hz).self_of_nhds (s t hz.1 x hz.2)
    · exact ready.mono fun _ hp z hz => (hp _ hz.1).atPt.zero _ hz.2
    · exact fun z hz => (h _ hz.1).atPt.free _ hz.2
    · exact fun z hz => (h _ hz.1).fam.mono fun _ hw => hw.equiv
  have := residual_neBot (0 : P)
  obtain ⟨p, hp, r⟩ := ((ready.filter_mono inf_le_left).and reg).exists
  exact ⟨p, to_path (fun t ht => (hp t ht).comp (contDiff_const.prodMk contDiff_id)),
    fun t ht x hx => r (t, x) ⟨ht, hx⟩⟩

omit [FiniteDimensional ℝ P] [CompleteSpace X] in
/-- Slow the deformation to preserve the endpoints. -/
private theorem slow {c : P × ℝ → DegreeData a Y}
    (h : ∀ t ∈ time, LocallySmoothFamily b c (0, t)) (s : Joint c)
    (h0 : RegularZero (c (0, 0)).f (c (0, 0)).isolatedSet)
    (h1 : RegularZero (c (0, 1)).f (c (0, 1)).isolatedSet) :
    ∃ d : P × ℝ → DegreeData a Y, (∀ t ∈ time, LocallySmoothFamily b d (0, t)) ∧ Joint d ∧
      (∀ p, d (p, 0) = c (0, 0)) ∧ (∀ p, d (p, 1) = c (0, 1)) := by
  let ρ (t : ℝ) := t * (1 - t)
  let r (z : P × ℝ) := (ρ z.2 • z.1, z.2)
  have rs : ContDiff ℝ ∞ r :=
    ((contDiff_snd.mul (contDiff_const.sub contDiff_snd)).smul contDiff_fst).prodMk contDiff_snd
  have eq t : r (0, t) = (0, t) := by simp [r]
  let d := c ∘ r
  have ed t : d (0, t) = c (0, t) := congrArg c (eq t)
  have rd : ∀ t ∈ time, LocallySmoothFamily b d (0, t) := by
    intro t ht
    apply LocallySmoothFamily.comp _ rs
    rw [eq]; exact h t ht
  refine ⟨d, rd, ?_, by simp [d, r, ρ], by simp [d, r, ρ]⟩
  intro t ht x hx
  let f := fun w : P × X => (d (w.1, t)).f w.2
  have sm : ContDiffAt ℝ ∞ f (0, x) :=
    ((rd t ht).sm x hx).self_of_nhds.comp (0, x) (f := fun w : P × X => ((w.1, t), w.2))
      ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)
  rw [ed] at hx
  by_cases hz : ρ t = 0
  · have eq0 : f ∘ (fun y => (0, y)) = (c (0, t)).f := by funext; simp [f, ed]
    apply along (fun y => (0, y)) x rfl (contDiff_const.prodMk contDiff_id) sm
    rw [eq0]
    rcases mul_eq_zero.mp hz with h'|h'
    · subst t; exact h0 x hx
    · obtain rfl := sub_eq_zero.mp h'; exact h1 x hx
  · let g (w : P × X) := ((ρ t)⁻¹ • w.1, w.2)
    have e : f ∘ g = fun w : P × X => (c (w.1, t)).f w.2 := by
      ext; simp [f, g, d, r, hz]
    apply along g (0, x) (by simp [g])
      ((contDiff_const.smul contDiff_fst).prodMk contDiff_snd) sm
    rw [e]
    exact s t ht x hx

omit [FiniteDimensional ℝ P] in
private theorem extend
    {f : ℝ → X → Y} {k : ℝ → Set X} {o : ∀ t, OrientationField a (f t)}
    (path : SmoothPath a b f k o)
    (F : P × ℝ → X → Y)
    (eq : (fun t => F (0, t)) = f)
    (equiv : ∀ t ∈ time, ∀ᶠ z in 𝓝 (0, t), Equivariant a b (F z))
    (sm : ∀ t ∈ time, ∀ x ∈ k t, ∀ᶠ w in 𝓝 ((0, t), x), ContDiffAt ℝ ∞ (uncurry F) w)
    (surj : ∀ t ∈ time, ∀ x ∈ k t,
      Surjective (fderiv ℝ (fun w : P × X => F (w.1, t) w.2) (0, x))) :
    ∃ c : P × ℝ → DegreeData a Y, (∀ t ∈ time, LocallySmoothFamily b c (0, t)) ∧ Joint c ∧
      ∀ t, c (0, t) = ⟨f t, k t, o t⟩ := by
  subst f
  obtain ⟨K, base, fam⟩ := exists_deform_prod (f := F) isCompact_Icc path.familyAt equiv
    (fun t ht x hx => (sm t ht x hx).mono fun _ hw => SmoothFamilyAt.of_contDiffAt hw)
  refine ⟨fun z => ⟨F z, K z, reorient (o z.2) (F z)⟩,
    fun t ht => ⟨fam t ht, fun x hx => sm t ht x (base t ▸ hx)⟩,
    fun t ht x hx => surj t ht x (base t ▸ hx), ?_⟩
  intro t
  simp only [base, reorient_self]

/-- Additive perturbation spanning uniformly in time, then persistence. -/
private theorem deform_path
    {f : ℝ → X → Y} {k : ℝ → Set X} {o : ∀ t, OrientationField a (f t)}
    (path : SmoothPath a b f k o) :
    ∃ (n : ℕ) (c : (Fin n → ℝ) × ℝ → DegreeData a Y),
      (∀ t ∈ time, LocallySmoothFamily b c (0, t)) ∧ Joint c ∧ ∀ t, c (0, t) = ⟨f t, k t, o t⟩ := by
  let L := {z : ℝ × X | z.1 ∈ time ∧ z.2 ∈ k z.1}
  have compact : IsCompact (Prod.map id a.orbitProjection '' L) := by
    convert UpperCompact.compact_graph (k := fun t => a.orbitProjection '' k t)
      isCompact_Icc (fun _ ht => (path.fam ht).upper) using 1
    ext ⟨t, w⟩
    constructor
    · rintro ⟨⟨s, x⟩, ⟨hs, hx⟩, e⟩
      obtain ⟨rfl, rfl⟩ : s = t ∧ a.orbitProjection x = w := Prod.mk.inj e
      exact ⟨hs, x, hx, rfl⟩
    · rintro ⟨ht, x, hx, rfl⟩
      exact ⟨(t, x), ⟨ht, hx⟩, rfl⟩
  have base := path.fam (t := 0) (by simp)
  obtain ⟨n, ν, hν, sp⟩ := exists_spanning_family (f := f) base.aGood base.bGood compact
    (fun _ hz => (path.fam hz.1).free _ hz.2)
    (fun _ hz => ((path.fam hz.1).soundAt hz.2).familyC)
    (fun _ hz => (path.fam hz.1).equiv)
    (fun _ hz => ((path.fam hz.1).soundAt hz.2).fredholm)
  use n
  refine extend path (fun z x => f z.2 x + ν x z.1) (by simp) ?_ ?_ ?_
  · intro t ht
    filter_upwards [continuousAt_snd.eventually (path.familyAt t ht)] with z hz g x
    rw [map_add]
    exact congrArg₂ _ (hz.equiv g x) (hν.equiv z.1 g x)
  · intro t ht x hx
    have rr : ContDiff ℝ ∞ (fun w : ((Fin n → ℝ) × ℝ) × X => (w.1.2, w.2)) :=
      contDiff_fst.snd.prodMk contDiff_snd
    filter_upwards [(rr.continuous.tendsto ((0, t), x)).eventually (path.smooth t ht x hx)]
      with w hw
    exact (hw.comp w rr.contDiffAt).add
      ((hν.sm.comp contDiff_snd).clm_apply contDiff_fst.fst).contDiffAt
  · exact fun t ht x hx => (sp (t, x) ⟨ht, hx⟩).surjective
      ((path.fam ht).soundAt hx).familyC.1 hν.sm

public theorem HomotopicData.exists_transverse {d e : DegreeData a Y} (h : HomotopicData a b d e)
    (h0 : RegularZero d.f d.isolatedSet) (h1 : RegularZero e.f e.isolatedSet) :
    ∃ p : ℝ → DegreeData a Y, p 0 = d ∧ p 1 = e ∧
      SmoothPath a b (fun t => (p t).f) (fun t => (p t).isolatedSet) (fun t => (p t).orientation) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ (p t).isolatedSet,
        Surjective (fderiv ℝ (Function.uncurry (fun s => (p s).f)) (t, x)) := by
  obtain ⟨p, rfl, rfl, path⟩ := h
  obtain ⟨n, c, rd, s, eq⟩ := deform_path path
  change ∀ t, c (0, t) = p t at eq
  obtain ⟨d, rd', s', d0, d1⟩ := slow rd s ((eq 0).symm ▸ h0) ((eq 1).symm ▸ h1)
  obtain ⟨u, pu, ru⟩ := regular_path rd' s'
  exact ⟨fun t => d (u, t), (d0 u).trans (eq 0), (d1 u).trans (eq 1), pu, ru⟩

end Yamabe.Degree

end

end OAI
