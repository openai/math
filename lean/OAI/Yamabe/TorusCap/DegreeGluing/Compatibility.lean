module

public import OAI.Yamabe.TorusCap.DegreeGluing.Definitions
public import OAI.Yamabe.CountTransfer.Compatibility
public import OAI.Yamabe.Localization.ExteriorConditions
import OAI.Yamabe.CountTransfer.GluedEquations
import OAI.Yamabe.TorusCap.DegreeGluing.Transmission
import OAI.Yamabe.TorusCap.DegreeGluing.ReferenceSize
import OAI.Yamabe.TorusCap.Boundary.Problem
import OAI.Yamabe.CountTransfer.Gluing
import OAI.Yamabe.TorusCap.Boundary.CollarStandardEquation
import OAI.Yamabe.TorusCap.CollarGauge.GaugeProblemValidity
import OAI.Yamabe.TorusCap.CollarGauge.GaugeParallelIdentities
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeSobolev
import OAI.Yamabe.TorusCap.Cigar.TransmissionConcrete
import OAI.Yamabe.TorusCap.Cigar.TransmissionIdentities
import OAI.Yamabe.TorusCap.ChamberDegree.ExteriorIdentities
import OAI.Yamabe.TorusCap.Slope.SlopeFacts
import OAI.Yamabe.TorusCap.Slope.SlopeRoots

/-!
# Producing the exterior and transmission hypotheses

Fix a sector, which we may complete by a cap for any of the finitely
many required labels for this fixed family index.

1. Such completions give the context for `BoundaryProblem.boundary_validity`: ellipticity in
   the sense of global Fredholm problems for admissible rows, as well as
   acyclicity of the cap linearization at the reference (split conditions).
2. For compactness (mod gauges) and freeness on guarded solutions, use the
   localization input. Instead of only boundary-identity gauges as in
   the compactness hypotheses, here we also allow parallel boundary values
   from the identity component of the centralizer. This choice preserves
   the guard. We still have freeness since we have it for *all* gauges
   on the exterior, and for boundary-identity gauges on the cap.
3. At split transmission the guarded cap piece reduces to the reference.
   For this we apply local uniqueness, using localization for proximity
   at a tolerance chosen in advance.
-/

namespace OAI

set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.TorusCap.DegreeGluing.Assembly
open Manifolds Monopole Gauge
open Cigar _root_.OAI.Yamabe.TorusCap.Boundary
open Localization.Seam
open Filter Topology

section Gauge
/-! ## Changing gauge group by boundary restriction -/

variable {p : BoundaryAction}

/-- A boundary-identity gauge is admissible for any window. -/
def liftDir (I : InteriorProblem p) (w : BoundarySubgroup p) (g : I.GaugeGroup)
    (hg : I.gaugeTrace g = 1) :
    I.Group w :=
  ⟨(g, 1), hg.trans (map_one w.traceHom).symm⟩

lemma passLimit (I : InteriorProblem p) (w : BoundarySubgroup p)
    (x : ℕ → I.Configurations) (x' : I.Configurations) (g : ℕ → I.GaugeGroup) (hg : ∀ n, I.gaugeTrace (g n) = 1)
    (hx : Tendsto (fun n => I.action.act (g n) (x n)) atTop (𝓝 x')) :
    ∃ a : ℕ → I.Group w,
      Tendsto (fun n => (I.constrainedAction w).act (a n) (x n)) atTop (𝓝 x') :=
  ⟨fun n => liftDir I w (g n) (hg n), hx⟩

/-- Freeness for the full group implies that for the pullback, if the
window is faithfully embedded. -/
lemma freePull (I : InteriorProblem p) (w : BoundarySubgroup p)
    (inj : Function.Injective w.traceHom) (x : I.Configurations) (free : I.action.Free x) :
    (I.constrainedAction w).Free x := by
  intro g hg
  have h₁ : g.fst = 1 := free hg
  have h₂ : g.snd = 1 := by
    apply inj
    rw [map_one, ← g.cond, h₁, map_one]
  exact LiePullback.ext h₁ h₂

lemma stablePull (I : InteriorProblem p) (w : BoundarySubgroup p) (u : Set I.Configurations)
    (inv : ∀ g k, I.gaugeTrace g = w.traceHom k → Set.MapsTo (I.action.act g) u u) :
    (I.constrainedAction w).Stable u :=
  fun g => inv g.fst g.snd g.cond

/-- In transmission it suffices to have exterior freeness and
boundary-identity freeness on the cap. -/
lemma freeTx (I J : InteriorProblem p) (w : BoundarySubgroup p)
    (inj : Function.Injective w.traceHom) (x : I.Configurations × J.Configurations) (free : I.action.Free x.1)
    (dirFree : ∀ g, J.action.act g x.2 = x.2 → J.gaugeTrace g = 1 → g = 1) :
    ((I.prod J).constrainedAction w.diag).Free x := by
  intro g hg
  have h₁ : g.fst.1 = 1 := free (congrArg Prod.fst hg)
  have c₁ : I.gaugeTrace g.fst.1 = w.traceHom g.snd := congrArg Prod.fst g.cond
  have c₂ : J.gaugeTrace g.fst.2 = w.traceHom g.snd := congrArg Prod.snd g.cond
  have h₃ : g.snd = 1 := by
    apply inj
    rw [map_one, ← c₁, h₁, map_one]
  have h₂ : g.fst.2 = 1 :=
    dirFree _ (congrArg Prod.snd hg) (by rw [c₂, h₃, map_one])
  exact LiePullback.ext (Prod.ext h₁ h₂) h₃

end Gauge

section Radius
/-! ## Choosing a proximity tolerance

Choose `ε` so small that the needed isolation statement holds wherever the
cigar regularity hypothesis holds. The set of required labeled caps is fixed and finite; we do
not yet need to know that regularity will actually hold. Later instantiate
for the given stage and sector, using the completions.
-/

variable {t : TorusAngles} {C : InteriorProblem traceAction} {z : C.Configurations} {ε : ℝ}

/-- Local isolation at scale ε. -/
def Isolated (t : TorusAngles) (C : InteriorProblem traceAction) (z : C.Configurations)
    (ε : ℝ) : Prop :=
  ∀ y, dist y z < ε → C.equation y = 0 → capRow t (C.traceMap y) = 0 →
    ∃ g : C.GaugeGroup, C.gaugeTrace g = 1 ∧ C.action.act g z = y

lemma isolated_small (t : TorusAngles) (C : InteriorProblem traceAction) (z : C.Configurations) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Regular t C z → Isolated t C z ε := by
  by_cases hr : Regular t C z
  · obtain ⟨r, hr', h⟩ := Metric.eventually_nhds_iff.mp hr.near
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr')] with ε hε
    exact fun _ y hy => h (hy.trans hε)
  · exact Eventually.of_forall (fun _ h => (hr h).elim)

/-- Proximity may be modulo boundary-identity gauges. -/
lemma capture (iso : Isolated t C z ε) (good : C.IsEquivariantProblem)
    (y : C.Configurations) (sol : C.equation y = 0) (row : capRow t (C.traceMap y) = 0)
    (g : C.GaugeGroup) (dir : C.gaugeTrace g = 1) (near : dist (C.action.act g y) z < ε) :
    ∃ g : C.GaugeGroup, C.gaugeTrace g = 1 ∧ C.action.act g z = y := by
  have sf : C.equation (C.action.act g y) = 0 := by
    rw [good.f_action, sol, map_zero]
  have sc : capRow t (C.traceMap (C.action.act g y)) = 0 := by
    rw [good.tr_action, dir, traceAction.action.one_act, row]
  obtain ⟨k, hk, kh⟩ := iso _ near sf sc
  refine ⟨g⁻¹ * k, ?_, ?_⟩
  · rw [map_mul, map_inv, dir, hk, inv_one, one_mul]
  · rw [AffineAction.mul_act, kh, AffineAction.inv_act_act]

def Small (k : ℕ) (ε : ℝ) : Prop :=
  ∀ p : FillingSide, ∀ t ∈ (p.slope k).labels,
    Regular t (capAt (p.slope k) t) (flatAt (p.slope k) t) →
      Isolated t (capAt (p.slope k) t) (flatAt (p.slope k) t) ε

lemma eventually_small (k : ℕ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small k ε := by
  unfold Small
  exact eventually_all.mpr fun p =>
    (eventually_all_finite (p.slope k).finite_labels).mpr fun _ _ => isolated_small ..

end Radius

section Sector
variable {s : CountTransfer} {e : FramedBundle s.exterior Tor3 SpinGaugeGroup} [Fact (e.bundle.Regular ⊤)]
variable (hs : s.Compatible) (he : s.Sector e)
include hs he

section BVP
/-! ## Completing by a cap -/

variable {p : FillingSide} {t : TorusAngles}

/-- Geometric consequences of completing the sector by one cap. -/
lemma completed (ht : t ∈ (s.slope p).labels) :
    Collar.CollarCompatible s.exteriorCollar e s.exteriorEquation ∧
    Collar.CollarCompatible (DiskBundle.tube (s.slope p)) (DiskBundle.framedSpinBundle (s.slope p) t) (DiskBundle.equation (s.slope p)) ∧
    (outside s e).IsEquivariantProblem ∧
    Regular t (capAt (s.slope p) t) (flatAt (s.slope p) t) ∧
    (∀ τ, (outside s e).Elliptic (ChamberDegree.incoming τ)) ∧
    ((outside s e).prod (capAt (s.slope p) t)).Elliptic
      ((ChamberDegree.incoming t).prod (incoming t)) := by
  obtain ⟨B, v, _, u, fr, hf⟩ := hs.fill he ht
  have hg := hf.glueReady hs
  have hl := hf.leftEq hs
  have hr := hf.rightEq hs

  refine ⟨?_, ?_, ?_⟩
  · have h := hg.left
    rw [hl, hs.left_collar] at h
    exact h
  · have h := hg.right
    rw [hr, hs.right_collar] at h
    exact h

  have hp := Slope.root_labels ht
  have : Fact ((s.bundleGluing p t e B v u fr).left.bundle.Regular ⊤) :=
    show Fact (e.bundle.Regular ⊤) from inferInstance
  have h := BoundaryProblem.boundary_validity hg hl hr (hs.right_collar p) rfl hp
  rw [hs.left_collar] at h
  obtain ⟨e_good, c_good, e_ell, ell, ac⟩ := h
  exact ⟨e_good, reference_regular hp c_good ac, e_ell, ell⟩

end BVP

section Exterior
/-! ## The exterior test data -/

variable {ρ : ℝ}

omit he in
lemma ext_width : 1 / 8 < s.exteriorCollar.width := by
  rw [hs.width]
  norm_num

lemma exteriorDomain_all (cl : OrbitDistanceControl s) :
    IsOpen {z : TorusAngles × (outside s e).Configurations | z.2 ∈ exteriorDomain s e ρ z.1} := by
  have h₁ : Continuous (fun z : TorusAngles × (outside s e).Configurations => s.clamp e.bundle (configuration z.2)) :=
    (cl.continuous e he).comp continuous_snd
  have h₂ := TemporalGauge.continuous_tubeSize hs.exterior_collar (ext_width hs) he.compatible
  exact (isOpen_lt h₁ continuous_const).inter (isOpen_lt h₂ continuous_const)

lemma preserveE (cl : OrbitDistanceControl s) (t : TorusAngles) (g : (outside s e).GaugeGroup)
    (k : (parallelSubgroup t).GroupType) (hk : (outside s e).gaugeTrace g = (parallelSubgroup t).traceHom k) :
    Set.MapsTo ((outside s e).action.act g) (exteriorDomain s e ρ t) (exteriorDomain s e ρ t) := by
  have hr : traceGaugeAction.act ((outside s e).gaugeTrace g) (referenceTrace t) = referenceTrace t := by
    rw [hk]
    exact parallelInclusion_act_reference t k
  intro x hx
  have h := TemporalGauge.tubeSize_act hs.exterior_collar (ext_width hs) he.compatible hr x
  exact ⟨lt_of_eq_of_lt (cl.invariant e he g x) hx.1, lt_of_eq_of_lt h hx.2⟩

lemma exterior (cl : OrbitDistanceControl s) (solo : ExteriorCompactness s e ρ) :
    (outsideData s e ρ).DegreeHypotheses := by
  -- A single completion yields exterior ellipticity for every axial parameter.
  obtain ⟨_, ht⟩ := (s.slope .old).labels_nonempty
  obtain ⟨pipe, _, good, _, ell, _⟩ := completed hs he ht
  refine
    { good := good, elliptic := ell, openU := ?_, stable := ?_, free := ?_, compact := ?_ }
  · exact (exteriorDomain_all hs he cl (ρ := ρ)).preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · intro t _
    exact stablePull _ _ _ (preserveE hs he cl t)
  · intro t x hx
    exact freePull (outside s e) (parallelSubgroup t) (parallelInclusion_injective t) x
      (fun {g} => solo.free (admitted_iff.mp hx) g)
  · -- The compactness assertion only permits diagonal boundary values,
    -- but localization already gives compactness using boundary-identity gauges.
    intro t x hx
    obtain ⟨t', x', hx', f, hf, ht', g, hg, h⟩ :=
      solo.compact t x (fun n => admitted_iff.mp (hx n))
    refine ⟨t', x', admitted_iff.mpr hx', f, hf, ht', ?_⟩
    exact passLimit (outside s e) torusSubgroup (fun n => x (f n)) x' g
      (fun n => (collarProblem_traceGauge_eq_one_iff pipe _).mpr (hg n)) h

end Exterior

section Transmission
/-! ## The transmission test data -/

variable {ρ ε : ℝ} {p : FillingSide} {t : TorusAngles}
variable (cap : Collar.CollarCompatible (DiskBundle.tube (s.slope p)) (DiskBundle.framedSpinBundle (s.slope p) t) (DiskBundle.equation (s.slope p)))
include cap

omit hs he cap in
lemma cap_width (p : Slope) : 1 / 8 < (DiskBundle.tube p).width := by
  rw [DiskBundle.tube_width]
  norm_num

lemma open_transmission (cl : OrbitDistanceControl s) : IsOpen (transmissionDomain s e ρ p t) := by
  have h₁ : IsOpen (exteriorDomain s e ρ t) :=
    (exteriorDomain_all hs he cl (ρ := ρ)).preimage
      ((continuous_const (y := t)).prodMk continuous_id')
  have hc := TemporalGauge.continuous_tubeSize cap.tube (cap_width _) cap.bundle
  have h₂ : IsOpen
      {y : (capAt (s.slope p) t).Configurations |
        TemporalGauge.tubeSize (DiskBundle.tube (s.slope p)) (DiskBundle.framedSpinBundle (s.slope p) t) t (configuration y) < ρ} :=
    (isOpen_lt hc (continuous_const (y := ρ))).preimage
      ((continuous_const (y := t)).prodMk continuous_id')
  exact h₁.prod h₂

lemma stable_transmission (cl : OrbitDistanceControl s) :
    (((outside s e).prod (capAt (s.slope p) t)).constrainedAction (transmissionSubgroup t)).Stable (transmissionDomain s e ρ p t) := by
  refine stablePull _ _ _ ?_
  intro g k hk z hz
  have hk₁ : (outside s e).gaugeTrace g.1 = (parallelSubgroup t).traceHom k := congrArg Prod.fst hk
  have hk₂ : (capAt (s.slope p) t).gaugeTrace g.2 = (parallelSubgroup t).traceHom k := congrArg Prod.snd hk
  refine ⟨preserveE hs he cl t _ _ hk₁ hz.1, ?_⟩
  have hr : traceGaugeAction.act ((capAt (s.slope p) t).gaugeTrace g.2) (referenceTrace t) = referenceTrace t := by
    rw [hk₂]
    exact parallelInclusion_act_reference t k
  exact lt_of_eq_of_lt
    (TemporalGauge.tubeSize_act cap.tube (cap_width _) cap.bundle hr z.2) hz.2

omit hs he in
/-- At split transmission local uniqueness modulo gauges applies (at
the chosen tolerance). -/
lemma cap_unique
    (reg : Regular t (capAt (s.slope p) t) (flatAt (s.slope p) t))
    (iso : Isolated t (capAt (s.slope p) t) (flatAt (s.slope p) t) ε)
    (tx : TransmissionCompactness s e ρ ε p t) :
    ∀ z ∈ transmissionSolutions t (outside s e) (capAt (s.slope p) t) 0 (transmissionDomain s e ρ p t),
      ∃ g : (capAt (s.slope p) t).GaugeGroup, (capAt (s.slope p) t).gaugeTrace g = 1 ∧
        (capAt (s.slope p) t).action.act g (flatAt (s.slope p) t) = z.2 := by
  intro z hz
  have sol := (transmission_iff (Set.left_mem_Icc.mpr zero_le_one)).mp hz
  obtain ⟨g, hg, near⟩ := (tx.near sol).cap
  obtain ⟨_, _, hf, hr⟩ := mem_txSol_iff.mp hz
  rw [transmissionRow_zero] at hr
  exact capture iso reg.good z.2 hf (congrArg Prod.snd hr)
    g ((collarProblem_traceGauge_eq_one_iff cap g).mpr hg) near

end Transmission

lemma compatibleProblems_of_small {ρ ε : ℝ} (hρ : 0 < ρ) (hε : Small s.index ε)
    (extR : ExteriorConditions s ρ ε) : CompatibleProblems s e ρ := by
  have hExterior := exterior hs he extR.clamp (extR.exterior e he)
  refine ⟨hExterior, ?_⟩
  intro p t ht

  obtain ⟨pipe, cap, good, reg, _, ell⟩ := completed hs he ht
  have iso := hε p t ht reg
  have tx := extR.transmission e he p t ht
  refine
    { good := good
      regular := reg
      weak_fredholm := hExterior.fredholm_weak t
      weak_isolatedLocus := hExterior.isolatedLocus_weakSol ((s.slope p).labels_subset_alcove ht) (Slope.res_labels ht)
      ell := ell
      transmission_open := open_transmission hs he cap extR.clamp
      stable := stable_transmission hs he cap extR.clamp
      free := ?_
      compact := ?_
      at_reference := ?_
      cap_unique := cap_unique cap reg iso tx }
  · intro h hh z hz
    exact freeTx _ _ _ (parallelInclusion_injective t) z
      (fun {g} => tx.free ((transmission_iff hh).mp hz) g)
      (fun _ => collarProblem_dirFree cap)
  · intro h z hh hz
    obtain ⟨h', x', y', sol', f, hf, hh', g, k, hg, hk, hx, hy⟩ :=
      tx.compact h (fun n => (z n).1) (fun n => (z n).2)
        (fun n => (transmission_iff (hh n)).mp (hz n))
    refine ⟨h', sol'.parameterRange, (x', y'), (transmission_iff sol'.parameterRange).mpr sol', f, hf, hh', ?_⟩
    exact passLimit ((outside s e).prod (capAt (s.slope p) t)) (transmissionSubgroup t)
      (fun n => z (f n)) (x', y') (fun n => (g n, k n))
      (fun n => Prod.ext ((collarProblem_traceGauge_eq_one_iff pipe (g n)).mpr (hg n))
        ((collarProblem_traceGauge_eq_one_iff cap (k n)).mpr (hk n)))
      (hx.prodMk_nhds hy)
  · -- Along the reference cap, the transmission guard amounts to the
    -- exterior guard alone, since the reference has size zero.
    intro x
    exact ⟨fun h => h.1, fun h => ⟨h, lt_of_eq_of_lt (tubeSize_capField ht) hρ⟩⟩

end Sector

public theorem _root_.OAI.Yamabe.TorusCap.DegreeGluing.eventually_compatibleProblems (k : ℕ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ s : CountTransfer, s.index = k → s.Compatible → Localization.Seam.ExteriorConditions s ρ ε →
        ∀ (e : FramedBundle s.exterior Tor3 SpinGaugeGroup) [Fact (e.bundle.Regular ⊤)], s.Sector e → CompatibleProblems s e ρ := by
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  filter_upwards [eventually_small k] with ε hε
  intro s hk hs extR e _ he
  subst k
  exact compatibleProblems_of_small hs he hρ hε extR

end Yamabe.TorusCap.DegreeGluing.Assembly

end

end OAI
