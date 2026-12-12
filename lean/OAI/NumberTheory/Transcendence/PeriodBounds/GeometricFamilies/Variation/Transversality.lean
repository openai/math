module

import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Variation.Coordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Variation.Derivatives
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Variation
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.LogBundle.Filtration
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Pullbacks
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalFlags
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.ParallelTransport
import OAI.NumberTheory.Transcendence.IteratedPeriods.HorizontalFrames
import OAI.NumberTheory.Transcendence.Curves.SolMaps
import all OAI.NumberTheory.Transcendence.Geo.Katz.FilteredJet
import all OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManinFiltration

-- For Roof.filtered (internal there)

/-!
# GriffithsVariation: holomorphic variation of the flag and Griffiths transversality

Apply Pith (analysis of period variation) to the flag.
Rank via the subbundle property. Lift sections through the
algebraic filtration; then Griffiths via Katz on that filtration.

Uses/adapts this project throughout, particularly
OAI.NumberTheory.Transcendence.IteratedPeriods (Griffiths for the filtered jet roof,
Variation for horizontality via span induction).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.PeriodDerivatives

open Function Filter _root_.Topology
open CategoryTheory AlgebraicGeometry Module Matrix Cell
open Geo OAI.NumberTheory.Transcendence.PeriodRelations.Marked.LogRecipe OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.GenericFiber
open OAI.NumberTheory.Transcendence.IteratedPeriods OAI.NumberTheory.Transcendence.IteratedPeriods.Katz
open FilteredBundleTheory

variable {A : Type} [CommRing A] {Z : Cell (SchFT A)}

/-- Small-diagram presentation, as in PeriodSystems. -/
public lemma present (h : Compatible Z) :
    ∃ (J : Type) (_ : SmallCategory J) (W : Cell J) (F : J ⥤ SNC A),
      Nonempty (Z ≅ inside (W.map F)) := by
  obtain ⟨Y, ⟨e⟩⟩ := h
  obtain ⟨W, hw⟩ := OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.induce Y
  exact ⟨_, inferInstance, W, CategoryTheory.inducedFunctor Y.X, by rw [hw]; exact ⟨e.symm⟩⟩

variable {J : Type} [SmallCategory J] (W : Cell J) (F : J ⥤ SNC A)

-- Transfer of filtration as in V.Griffiths
section
variable (d : ℤ)

def im (p : ℤ) :=
  Set.range ((W.cohNat ((Loginc A p).whisker F.op)).H d)

attribute [local irreducible] coh cohNat Cx.Hom.H DiffSpace.derived DiffSpace.derivedF DiffSpace.incF in
lemma mem (p : ℤ) (s) :
    s ∈ Set.range ((deck (W.map F)).incH p d) ↔
      Log.map W F d s ∈ im W F d p :=
  IteratedPeriods.mem_range_iff_of_surjective_of_injective _ _ (W.HMapEquiv F (LogF A p) A d).surjective
    (W.HMapEquiv F (Geo.Log A) A d).injective
    (((W.map F).cohNat (Loginc A p)).H d) _
    (W.HMapEquiv_nat F _ A A (Loginc A p)) s

attribute [local irreducible] CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg

section
open LogFam LogSch

private lemma log_inclusion_heq (p : ℤ) :
    HEq ((Loginc A p).whisker F.op) (((coeffs (Log.compact F)).cut p).ι.rg) := by
  have h : ((Loginc A p).whisker F.op) =
      (DiffSpace.incF p).eval (F ⋙ spaces (SnPair.log (Sp A))) :=
    ((DiffSpace.incF p).eval_reindex (spaces (SnPair.log (Sp A))) F).symm
  have he : F ⋙ spaces (SnPair.log (Sp A)) = spaces (Log.compact F) := rfl
  exact (heq_of_eq h).trans ((IteratedPeriods.eval_heq (DiffSpace.incF p) he).trans
    (heq_of_eq (IteratedPeriods.incF_eval_eq_cut_rg (Log.compact F) p)))

private lemma log_range_heq (p : ℤ) :
    HEq (im W F d p) (Set.range (((coeffs (Log.compact F)).cut p).ι.hcell W d)) := by
  have h : (DiffSpace.derivedF p).eval (spaces (Log.compact F)) = F.op ⋙ LogF A p := rfl
  apply IteratedPeriods.cohomology_range_heq W d
  · exact h.symm.trans (IteratedPeriods.cut_rsections_eq_derivedF (Log.compact F) p).symm
  · exact (DR_pre (SnPair.log (Sp A)) F).symm.trans
      (IteratedPeriods.rsections_eq_derived (Log.compact F)).symm
  · exact log_inclusion_heq F p

private lemma mem_log_filtration (p : ℤ) (x : LogFam.hcell (Log.compact F) W d) :
    x ∈ im W F d p ↔ hcoeff (Log.compact F) (spScalars A) W d x ∈
      Set.range (((coeffs (Log.compact F)).cut p).ι.hcell W d) := by
  have ambient : LogFam.hcell (Log.compact F) W d = (coeffs (Log.compact F)).hcell W d :=
    congrArg (fun G => (W.coh G).H d) (IteratedPeriods.rsections_eq_derived (Log.compact F)).symm
  exact IteratedPeriods.mem_of_heq (congrArg (fun G : AddCommGrpCat => (G : Type)) ambient)
    (IteratedPeriods.hcoeff_apply_heq W d (Log.compact F) (spScalars A) x)
    (log_range_heq W F d p)

lemma filtered_katz [IsRegularRing A] (a : Axis A) (p : ℤ) :
    Set.MapsTo (LogFam.katz (Log.compact F) a.proj a.dt W d)
      (im W F d p) (im W F d (p - 1)) := by
  intro x hx
  apply (mem_log_filtration W F d (p - 1) _).mpr
  rw [hcoeff_katz]
  exact Geo.Katz.FilteredJet.mapsTo_connection p (Log.transverse F a).regular W d
    ((mem_log_filtration W F d p x).mp hx)

end

attribute [local irreducible] coh cohNat Cx.Hom.H DiffSpace.derived DiffSpace.derivedF DiffSpace.incF

lemma filtered [IsRegularRing A] (a : Axis A) (e : Z ≅ inside (W.map F)) (p : ℤ) (x) :
    enter _ e d (Log.op W F a d ((deck (W.map F)).incH p d x)) ∈ blade _ e d (p - 1) := by
  suffices Log.op W F a d _ ∈ Set.range ((deck (W.map F)).incH (p - 1) d) from
    this.elim fun y h => ⟨y, congrArg (enter _ e d) h⟩
  rw [mem, Log.op_eq]
  exact filtered_katz W F d a p ((mem ..).mp ⟨x, rfl⟩)

end

open OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison Groups OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

variable {k : Type} [Field k] [Algebra k ℂ] [Algebra k A]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {s : LocalEvaluationFamily k V A} {d : ℤ}
  {n : Type} [Fintype n] [DecidableEq n]

variable {R : FlatBettiFrame s Z d n} {M : V → MHS n} (h : ∀ y : s.U, FitsMHS _ (R.b y) (M y)) {x : V}

section
include h
variable [Mixed] [Tagging]

lemma flag {X : Cell (SNC A)} (e : Z ≅ inside X)
    (b : FilteredBundle X) (hx : x ∈ s.U) (p : ℤ) :
    (M x).F p = (blade X e d p).spanMap (R.view x) := by
  have v : (readout (R.b ⟨x, hx⟩)).comp (R.view x) = Z.periodN (s.g x) d :=
    LinearMap.ext (R.is_view ⟨x, hx⟩)
  rw [(Tagging.fits_iff.mp (h ⟨x, hx⟩)).F, ← blade_span e _ _ b,
    ← v, ← Submodule.spanMap_spanMap, Submodule.spanMap_eq_map]
  exact Submodule.comap_map_eq_of_injective (readout_bijective _).1 _

-- Read rank as trace of an idempotent via a frame (cf. Drapery).
lemma uniform [Algebra ℚ A] [IsRegularRing A]
    {X : Cell (SNC A)} (e : Z ≅ inside X) (b : FilteredBundle X)
    (bed : DRCoho Z d) (g : Basis n A (Z.HN d))
    (hx : x ∈ s.U) (p : ℤ) :
    ∀ᶠ y in 𝓝 x, finrank ℂ ((M y).F p) ≤ finrank ℂ ((M x).F p) := by
  obtain ⟨q, idem, eq⟩ := visor b e g p
  let f (y : V) : ℤ := finrank ℂ ((M y).F p)
  have : ContinuousAt f x := by
    apply Complex.isClosedEmbedding_intCast.isInducing.continuousAt_iff.mpr
    refine (s.hol q.trace x hx).continuousAt.congr ?_
    filter_upwards [s.op.mem_nhds hx] with y hy
    obtain ⟨P, per⟩ := (bed.period (R.b ⟨y, hy⟩) g).exists
    dsimp only [Function.comp_apply, f]
    rw [Int.cast_natCast, MarkedSystems.fiber_trace idem, eq per (h ⟨y, hy⟩)]
    exact congrArg _ (rank_mul_eq_right_of_isUnit_det P.val _
      ((isUnit_iff_isUnit_det _).mp P.isUnit)).symm
  filter_upwards [this.tendsto.eventually (show ∀ᶠ z in 𝓝 (f x), z = f x by simp)] with y e
  exact (Int.ofNat_inj.mp e).le

end

/-- Existence of lifts passes to span. Adapted from IteratedPeriods.HodgeVariation. -/
lemma span_lift {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (F : V → Fil G) (x : V) (p : ℤ)
    {t : Set G} {v : G} (hv : v ∈ Submodule.span ℂ t)
    (h : ∀ w ∈ t, ∃ s, IsSection F x p s ∧ s x = w ∧ ∀ a, fderiv ℂ s x a ∈ F x (p-1)) :
    ∃ s, IsSection F x p s ∧ s x = v ∧ ∀ a, fderiv ℂ s x a ∈ F x (p-1) := by
  induction hv using Submodule.span_induction with
  | mem w hw => exact h _ hw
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

section
variable [Mixed] [Tagging] [CohomologyFiberLaws] [BettiMarkingLaws] [Betti.AnRegular]
  [Betti.StiffGeometry] [LogFam.EvalFacts]

attribute [local irreducible] coh cohNat Cx.Hom.H DiffSpace.derived DiffSpace.derivedF DiffSpace.incF

include h in
lemma standard [Algebra.IsStandardSmooth k A]
    (hz : Compatible Z) (g : Basis n A (Z.HN d))
    (hx : x ∈ s.U) :
    Horizontal (fun y => (M y).F) x := by
  have dR := CohomologyFiberLaws.bundle (algebraMap k ℂ) hz d
  obtain ⟨J, _, W, F, ⟨e⟩⟩ := present hz
  obtain ⟨ι, _, _, a, ax⟩ := GeometricFamilies.Variation.exists_coordinates k A
  have b := filteredBundle_of_smooth (W.map F) (algebraMap k ℂ)
  have : IsRegularRing A := .of_smooth k A
  have : CharZero k := CharZero.of_module ℂ
  let : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ k)
  refine ⟨uniform h e b dR g hx, ?_⟩
  intro p v hv
  rw [flag h e b hx] at hv
  apply span_lift _ _ _ hv
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  obtain ⟨hol, der⟩ := R.diff W F e ax hx ((deck (W.map F)).incH p d u)
  refine ⟨_, ⟨hol, ?_⟩, rfl, fun v => ?_⟩
  · filter_upwards [s.op.mem_nhds hx] with y hy
    rw [flag h e b hy]
    exact Submodule.mem_spanMap_of_mem _ ⟨u, rfl⟩
  · rw [der, flag h e b hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.mem_spanMap_of_mem _ (filtered W F d (a i) e p u))

end

/-! ## Localizing tests
Parameter maps lift locally to any principal chart through the point.
Thus reduce horizontal variation to the case with coordinates
and frame as desired (two localizations).
-/

variable {B : Type} [CommRing B] [Algebra k B] [Algebra A B]

open Analytic in
lemma sprig [FiniteDimensional ℂ V] [IsScalarTower k A B]
    (hx : x ∈ s.U) (r : A) (hr : s.g x r ≠ 0) [IsLocalization.Away r B] :
    ∃ t : LocalEvaluationFamily k V B, x ∈ t.U ∧ t.U ⊆ s.U ∧
      ∀ y ∈ t.U, (t.g y).comp (algebraMap A B) = s.g y := by
  let := Plots.ofComplex V
  obtain ⟨U, sub, o, xu⟩ := mem_nhds_iff.mp (inter_mem (s.op.mem_nhds hx)
    ((s.hol r x hx).continuousAt.eventually_ne hr))
  let p (y : U) : Sol (algebraMap k ℂ) A :=
    ⟨s.g y, DFunLike.congr_fun (s.base y (sub y.property).1)⟩
  classical
  let q (y : U) := Sol.liftAway B r (p y) (isUnit_iff_ne_zero.mpr (sub y.property).2)
  let w y := if hy : y ∈ U then q ⟨y, hy⟩ else q ⟨x, xu⟩
  have e y (hy : y ∈ U) a : w y (algebraMap A B a) = s.g y a := by
    rw [show w y = _ from dite_eq_left hy]; exact Sol.liftAway_apply ..
  refine ⟨⟨U, o, fun y => (w y).toRingHom, fun _ _ => RingHom.ext (w _).commutes, ?_⟩,
    xu, fun _ h => (sub h).1, fun y hy => RingHom.ext (e y hy)⟩
  intro b y hy
  have : RegAt .hol w y := (Sol.regAt_restrict_iff (Submonoid.powers r)).mp (by
    rw [Sol.regAt_iff]
    filter_upwards [o.mem_nhds hy] with z hz a
    exact holAt_iff.mpr ((s.hol a z (sub hz).1).congr
      (mem_of_superset (o.mem_nhds hz) (fun v hv => (e v hv a).symm))))
  exact holAt_iff.mp (((Sol.regAt_iff.mp this).self_of_nhds) b)

variable [FiniteDimensional ℂ V]
attribute [local irreducible] FitsMHS
include h

-- The marked Betti basis pulls back (flatness still via
-- evB on path probes). Cf e.g. OAI.NumberTheory.Transcendence.PeriodRelations.Tame.GlobalStrata.
attribute [local irreducible] Sp.pt in
attribute [local implicit_reducible] LocalEvaluationFamily.pt ContinuousMap.inclusion in
lemma localized [IsScalarTower k A B]
    (hx : x ∈ s.U) (r : A) (hr : s.g x r ≠ 0) [IsLocalization.Away r B]
    {Y : Cell (SchFT B)} {u : Along Y Z (Sp.map (algebraMap A B))}
    (c : u.IsCart) :
    ∃ (t : LocalEvaluationFamily k V B) (T : FlatBettiFrame t Y d n),
      x ∈ t.U ∧ ∀ y : t.U, FitsMHS _ (T.b y) (M y) := by
  obtain ⟨t, hx, sub, eq⟩ := sprig (B := B) hx r hr
  let i := ContinuousMap.inclusion sub
  have e (y : t.U) :
      (Sp.map (algebraMap A B)).pt (Sp.pt (t.g y)) = Sp.pt (s.g (i y)) := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    exact congrArg Sp.pt (eq y y.property)
  let b y := (R.b (i y)).map (c.pullBEquiv ℚ d (e y))
  have hb y j : u.pullB ℚ d (e y) (R.b (i y) j) = b y j :=
    (Basis.map_apply (R.b (i y)) (c.pullBEquiv ℚ d (e y)) j).symm
  refine ⟨t, ⟨b, ?_⟩, hx, fun y => FitsMHS.pull (h (i y)) c (e y) (hb y)⟩
  intro p j
  obtain ⟨w, hw⟩ := R.flat (i.comp p) j
  have pe : ∀ z, (Sp.map (algebraMap A B)).pt ((t.pt.comp p) z) =
      (s.pt.comp (i.comp p)) z := fun z => e (p z)
  exact ⟨u.probePull ℚ d pe w, fun z => (u.evB_probePull ℚ d pe z
    (show _ = Sp.pt (t.g (p z)) from rfl) (show _ = Sp.pt (s.g (i (p z))) from rfl)
    (e (p z)) w).trans
      ((congrArg (u.pullB ℚ d (e (p z))) (hw z)).trans (hb (p z) j))⟩

variable [Mixed] [Tagging] [CohomologyFiberLaws] [BettiMarkingLaws] [Betti.AnRegular]
  [Betti.StiffGeometry] [LogFam.EvalFacts]

lemma unframed [Algebra.IsStandardSmooth k A]
    (hz : Compatible Z) (hx : x ∈ s.U) :
    Horizontal (fun y => (M y).F) x := by
  obtain ⟨r, hr, hg⟩ :=
    (CohomologyFiberLaws.bundle (algebraMap k ℂ) hz d).local_basis _ (R.b ⟨x, hx⟩)
  let C := Localization.Away r
  have : Algebra.IsStandardSmooth A C := .localization_away r
  have : Algebra.IsStandardSmooth k C := .trans k A C
  have c := Z.isCart_bc (Sp.map (algebraMap A C))
  obtain ⟨t, T, hx, ht⟩ := localized h hx r hr c
  obtain ⟨g⟩ := hg c (IsLocalization.Away.algebraMap_isUnit r)
  exact standard ht (hz.pull c) g hx

/-- Horizontal variation in any test, with no frame required. -/
public theorem horizontal [Algebra.Smooth k A]
    (hz : Compatible Z) (hx : x ∈ s.U) :
    Horizontal (fun y => (M y).F) x := by
  have : (RingHom.ker (s.g x)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨r, hr, std⟩ :=
    Algebra.IsSmoothAt.exists_notMem_isStandardSmooth k (RingHom.ker (s.g x))
  have c := Z.isCart_bc (Sp.map (algebraMap A (Localization.Away r)))
  obtain ⟨t, T, hx, ht⟩ := localized h hx r hr c
  exact unframed ht (hz.pull c) hx

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.PeriodDerivatives
