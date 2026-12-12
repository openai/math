module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManinComparison
public import OAI.NumberTheory.Transcendence.IteratedPeriods.LocalBettiFrames
import OAI.NumberTheory.Transcendence.Groups.Hodge.Continuity
import OAI.NumberTheory.Transcendence.IteratedPeriods.FiberFiltrations
import OAI.NumberTheory.Transcendence.IteratedPeriods.FrameComparison
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-!
# Hodge variation on a cohomology family

Local Betti frames transported over the base identify the derivative of
the comparison with the Gauss–Manin connection. Its filtration bounds
give Griffiths transversality and continuity of the Deligne torus action.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Filter Groups Module Matrix MumfordTate.H.VHS Geo LogFam
open scoped Topology Matrix.Norms.Elementwise

variable {ι n : Type} [Fintype ι] {B : RationalPrincipalOpen ι} {X : CohomologyFamily B}

namespace CohomologyFamily

variable [Fintype n] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set E} (op : IsOpen U) {u : C(U,B.domain)}
  (s : X.Sheet n u) (f : E → ι → ℂ)
  (eq : ∀ x : U, f x.val = (u x).val)
  (ha : AnalyticOnNhd ℂ f U)
  (x : U)

include op eq ha

private lemma analyticAt_fderiv_of_eventuallyEq_comp {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : (ι → ℂ) → G} (a : AnalyticAt ℂ g (u x).val)
    (c : E → G) (hc : ∀ᶠ y in 𝓝 x, c y.val = g (u y).val) :
    AnalyticAt ℂ c x.val ∧
    ∀ v, fderiv ℂ c x.val v = fderiv ℂ g (u x).val (fderiv ℂ f x.val v) := by
  have ev : c =ᶠ[𝓝 x.val] g ∘ f := by
    rw [← op.nhdsWithin_eq x.property]
    exact (eventually_nhds_subtype_iff ..).mp (hc.mono fun y hy => by
      rw [Function.comp_apply,hy,eq])
  rw [← eq] at *
  have b := ha _ x.property
  exact ⟨(a.comp b).congr ev.symm, fun v => by
    rw [ev.fderiv_eq, fderiv_comp _ a.differentiableAt b.differentiableAt]
    rfl⟩

variable {D : ι → X.HN →+ X.HN} (h : IsGaussManin X D)
include h

open Classical in
private lemma analyticAt_periodCoordinates (t : X.HN) (c : E → n → ℂ)
    (hc : ∀ y : U, c y.val = X.periodCoordinates (s.b y) t) :
    AnalyticAt ℂ c x.val ∧
    ∀ v, fderiv ℂ c x.val v = ∑ i, fderiv ℂ f x.val v i • X.periodCoordinates (s.b x) (D i t) := by
  have := op.locallyPathConnectedSpace
  obtain ⟨V,p,q⟩ := s.exists_eventually_compatible_patch x
  obtain ⟨hx,e⟩ := q.self_of_nhds
  let z : V := ⟨_, hx⟩
  have r := analyticAt_fderiv_of_eventuallyEq_comp op f eq ha x (h.analytic p t _ hx) c (q.mono fun y hy => by
    obtain ⟨hy,ey⟩ := hy
    rw [hc,Patch.sectionPeriods,dite_eq_left hy,ey])
  refine ⟨r.1, fun v => (r.2 v).trans ((h.deriv p t z _).trans ?_)⟩
  rw [show p.b z = s.b x from e]

variable (cal : FamilyCalibration)
include cal

private lemma analyticAt_comparison [DecidableEq n] (e : X.Frame n)
    (c : E → Matrix n n ℂ) (hc : ∀ y : U, c y.val = (X.comparison e (s.b y)).val) :
    AnalyticAt ℂ c x.val ∧ ∀ v, fderiv ℂ c x.val v =
      - ((∑ i, fderiv ℂ f x.val v i • (X.connection e i).map (B.evaluate (u x))) * c x.val) := by
  have := op.locallyPathConnectedSpace
  obtain ⟨V,p,q⟩ := s.exists_eventually_compatible_patch x
  obtain ⟨hx,ex⟩ := q.self_of_nhds
  let z : V := ⟨_, hx⟩
  have r := analyticAt_fderiv_of_eventuallyEq_comp op f eq ha x (analyticOnNhd_comparison cal e p h _ hx) c (q.mono fun y hy => by
    obtain ⟨hy,ey⟩ := hy
    rw [hc, show (p.comparisonFamily e).comparison (u y).val = _ from p.comparisonFamily_comparison e ⟨_, hy⟩, ey])
  refine ⟨r.1, fun v => (r.2 v).trans ((isConnection cal e h p z _).trans ?_)⟩
  rw [show p.b z = s.b x from ex, hc]
  rfl

variable [Mixed] [EvalFacts] (good : GaussManinLaws X D)
include good

private lemma horizontal (g : E → Fil (n → ℂ)) (hg : ∀ y : U, g y.val = X.F (s.b y)) :
    Horizontal g x.val where
  rank p := by
    filter_upwards [op.eventually_mem x.property] with y hy
    rw [hg, show g y = _ from hg ⟨y,hy⟩]
    exact (X.finrank_hodge_eq cal _ _ p).le
  lift p v hv := by
    classical
    have e (y : U) (j) := (congrFun (hg y) j).trans (X.periodCoordinates_spanMap_hodge cal _ _).symm
    rw [e, Submodule.spanMap] at hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨t,ht,rfl⟩ := hw
      let c z := if hz : z ∈ U then X.periodCoordinates (s.b ⟨_, hz⟩) t else 0
      have hc (y : U) : c y.val = X.periodCoordinates (s.b y) t := dite_eq_left y.property
      obtain ⟨a,d⟩ := analyticAt_periodCoordinates op s f eq ha x h t c hc
      refine ⟨c, ⟨a,?_⟩, hc x, fun b => ?_⟩
      · filter_upwards [op.eventually_mem x.property] with z hz
        let y : U := ⟨z,hz⟩
        rw [show z = y.val from rfl, e,hc]
        exact Submodule.mem_spanMap_of_mem _ ht
      · rw [e,d]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.mem_spanMap_of_mem _ (good.filtered i p ht))
    | zero =>
      exact ⟨fun _ => 0, ⟨analyticAt_const, Eventually.of_forall fun y => Submodule.zero_mem _⟩, rfl, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨u,hu,rfl,du⟩ := a
      obtain ⟨v,hv,rfl,dv⟩ := b
      refine ⟨u+v, ⟨hu.hol.add hv.hol,
        (hu.mem.and hv.mem).mono fun _ h => Submodule.add_mem _ h.1 h.2⟩,
        rfl, fun b => ?_⟩
      rw [fderiv_add hu.hol.differentiableAt hv.hol.differentiableAt]
      exact Submodule.add_mem _ (du b) (dv b)
    | smul k _ _ a =>
      obtain ⟨u,hu,rfl,d⟩ := a
      refine ⟨fun y => k • u y, ⟨analyticAt_const.fun_smul hu.hol,
        hu.mem.mono fun _ h => Submodule.smul_mem _ k h⟩, rfl, fun b => ?_⟩
      rw [fderiv_fun_const_smul hu.hol.differentiableAt]
      exact Submodule.smul_mem _ k (d b)

variable [DecidableEq n]

private lemma pullProperties : PullProperties s f where
  horizontal := fun _ hg y => horizontal op s f eq ha y h cal good _ hg
  ode e c hc :=
    ⟨fun _ hy => (analyticAt_comparison op s f eq ha ⟨_, hy⟩ h cal e c hc).1,
      fun y => (analyticAt_comparison op s f eq ha y h cal e c hc).2⟩
  continuous_hod z := by
    classical
    let g y := if hy : y ∈ U then X.F (s.b ⟨_, hy⟩) else fun _ => ⊥
    have hg (y : U) : g y.val = X.F (s.b y) := dite_eq_left y.property
    let M y := X.mhs cal (s.b y)
    refine continuous_iff_continuousAt.mpr fun y =>
      Subspace.Approaches.tendsto_hodgeAction (M := M) (N := M y) (l := 𝓝 y) ?_ ?_ z
    · have := op.locallyPathConnectedSpace
      intro w
      filter_upwards [pathComponentIn_mem_nhds (x := y) univ_mem] with v hv
      obtain ⟨p,-⟩ := hv
      change X.W (s.b v) w = _
      rw [← s.travels (.mk p), ((cal X).well n).W_transportFrame]
      rfl
    · intro p a hmem
      obtain ⟨c,t,rfl,-⟩ := (horizontal op s f eq ha y h cal good g hg).lift p a (by rw [hg]; exact hmem)
      exact ⟨fun v => c v.val, t.hol.continuousAt.tendsto.comp (continuous_subtype_val.tendsto y),
        ((continuous_subtype_val.tendsto y).eventually t.mem).mono fun v hv =>
          show c v.val ∈ X.F (s.b v) p from (hg v) ▸ hv⟩

end CohomologyFamily

public theorem FamilyVariation.of_gaussManinTheory [Mixed] [EvalFacts]
    (flags : CohomologyFiberFiltrations) (cal : FamilyCalibration) (bundle : GaussManinTheory) : FamilyVariation := by
  intro ι _ B X n _ _
  obtain ⟨D,h,-⟩ := (bundle X).gm_exists
  exact {
    frame e := {
      analytic p := analyticOnNhd_comparison cal e p h
      isConn := isConnection cal e h
      projF := X.exists_hodgeProjector cal e
      projW := X.exists_weightProjector cal flags e
    }
    pull op _ s f eq ha := CohomologyFamily.pullProperties op s f eq ha h cal ((bundle X).good D h)
    rank b := X.finrank_hodgeWeight_eq cal b flags
  }

end OAI.NumberTheory.Transcendence.IteratedPeriods
