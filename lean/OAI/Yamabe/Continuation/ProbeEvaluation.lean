module
public import OAI.Yamabe.Continuation.EvaluatedProbes
public import OAI.Yamabe.Gauge.Configuration
public import OAI.Yamabe.Manifolds.Bundle.MixedConfigs
public import OAI.Yamabe.Monopole.FamilyDef
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Sobolev.Order
import OAI.Yamabe.Monopole.ConfigurationJoin
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Monopole.OperatorNaturality
import OAI.Yamabe.Monopole.PrescriptionPullback
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Gauge.SobolevEquation
import OAI.Yamabe.Manifolds.Bundle.SobolevConnections
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Manifolds.Bundle.SobolevFamilies
import OAI.Yamabe.Continuation.ProbeIsometries
import OAI.Yamabe.Continuation.ResolventEstimates
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Riemannian.SmoothFamilies

namespace OAI

/-!
# Proofs: evaluation properties of resolvent probes

* Pointwise bound: independent of the configuration, by induction and maximum principle.
* For smooth parameter dependence of iterated probe fields we again induct on probes. If the
  configuration varies in Sobolev order m+1 then the self-dual curvature varies in
  order m; applying the resolvent gains two derivatives. `MixedSection` expresses the
  smooth dependence on parameters into these Sobolev spaces.
* Consequently at a single configuration of order m+1 the probes are of order m+2
  and satisfy the resolvent PDE. This is for any m high; in particular for smooth
  configurations the probes are smooth. Uniqueness here is simply `IteratedProbe.eval_unique`
  (build a finite tail-closed family and apply PDE uniqueness one probe at a time).
* A source uses finitely many probes and the spinor itself, still giving order m+1.
* Finally covariance under gauge follows from that of curvature and the resolvent.

Even under the weaker assumption of a C¹ configuration (rather than Sobolev),
we show covariance, pointwise bound and uniqueness. These statements do not
require existence of classical solutions to all the resolvent equations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Continuation.ResolventProbe

open scoped Yamabe.NormedInstances
open Manifolds Monopole Gauge Sobolev

venue X (Rn 4)
variable [Boundaryless X] [CompactSpace X]
variable {P : Bundle X SO4} {B B' : Bundle X SpinGaugeGroup} {q : Equation X} {c : Configuration X} {m : ℕ} [HighOrder m]
variable {T : Type} [TopologicalSpace T] [Space T]

/-! ## Bounds and uniqueness -/

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] in
private theorem conn_smooth (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    (hq : q.RegularBackground P) (hc : B.SmoothConfig 1 c) :
    B.SmoothConnection 1 (q.conn c.A) := by
  subst P
  exact (Bundle.smoothConnection_joinConn_iff (hB.of_le le_top)).mpr
    ⟨fun x => (hq.alpha x (Set.mem_univ x)).of_le le_top, hc.A⟩

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] in
private theorem metric_smooth (hq : q.RegularBackground P) :
    q.metric.SmoothMetric ⊤ :=
  fun x => (hq.solder x (Set.mem_univ x)).metric

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
/-- Each auxiliary field is uniformly bounded over all configurations, bundles, and
equation data. -/
public theorem IteratedProbe.bdd_eval (s : IteratedProbe P) :
    ∃ M : ℝ, ∀ (B : Bundle X SpinGaugeGroup) (q : Equation X) (c : Configuration X),
      B.Regular ⊤ → B.rotationBundle = P → q.RegularBackground P → B.SmoothConfig 1 c →
      ∀ x, ‖s.eval q B c x‖ ≤ M := by
  induction s with
  | start ε f =>
    obtain ⟨M, hM⟩ := f.bounded
    refine ⟨M, fun B q c hB hr hq hc => ?_⟩
    rw [IteratedProbe.eval]
    exact R_bound norm_uRep hB (metric_smooth hq) (conn_smooth hB hr hq hc) ε.property.le
      (fun x => hM x _)
  | more ε a s ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨C, hC⟩ := (isCompact_range a.property.continuous.norm).bddAbove
    refine ⟨C * M, fun B q c hB hr hq hc => ?_⟩
    rw [IteratedProbe.eval]
    refine R_bound norm_uRep hB (metric_smooth hq) (conn_smooth hB hr hq hc) ε.property.le (fun x => ?_)
    rw [norm_smul]
    have hx : ‖a.val x‖ ≤ C := hC (Set.mem_range_self x)
    exact mul_le_mul hx (hM B q c hB hr hq hc x) (norm_nonneg _) ((norm_nonneg _).trans hx)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
/-- Characterization by a simultaneous finite system. -/
public theorem IteratedProbe.eval_unique
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    (hq : q.RegularBackground P) (hc : B.SmoothConfig 1 c)
    (S : Finset (IteratedProbe P)) (hs : ∀ s ∈ S, s.tail ∈ S)
    (u : (↥S) → X → AuxiliaryFiber) (hu : ∀ i, (uBundle B).SmoothSection 2 (u i))
    (h : ∀ i : (↥S), Helmholtz (uBundle B) q.metric (uConn q c) i.val.scale (u i) =
      fun x => i.val.rhs x
        (input q B c x, u ⟨i.val.tail, hs i.val i.property⟩ x)) :
    ∀ i : (↥S), u i = i.val.eval q B c := by
  rintro ⟨s, hs'⟩
  change u ⟨s, hs'⟩ = s.eval q B c
  induction s with
  | start ε f =>
    rw [IteratedProbe.eval]
    exact (R_eq_of_helm norm_uRep hB (metric_smooth hq) (conn_smooth hB hr hq hc) ε.property.le
      (hu ⟨_, hs'⟩) (h ⟨_, hs'⟩)).symm
  | more ε a s ih =>
    simp only [IteratedProbe.eval]
    rw [← ih (hs _ hs')]
    exact (R_eq_of_helm norm_uRep hB (metric_smooth hq) (conn_smooth hB hr hq hc) ε.property.le
      (hu ⟨_, hs'⟩) (h ⟨_, hs'⟩)).symm

/-! ## Smoothness in families -/

section Families

variable {q : T → Equation X} {c : T → Configuration X}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] in
private theorem metric_fam (hq : Equation.RegularFamily P q) :
    ((tangentBundle X).pull Prod.snd).SmoothFiberMetric ⊤ (fun z => (q z.1).metric z.2) :=
  fun z => (hq.solder z.1 z.2 (Set.mem_univ z.2)).metric

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] [CompactSpace X] in
private theorem cmix_conn
    (hB : B.Regular ⊤) (hq : Equation.RegularFamily B.rotationBundle q)
    (hc : ∀ t x, B.MixedConfig ⊤ (m+1) c t x)
    (t : T) (x : X) :
    B.MixedConnection ⊤ (m+1) (fun p => (q p).conn (c p).A) t x := by
  refine Bundle.MixedConnectionWithin.of_push₂ (hB x) SpinGaugeGroup.rot SpinGaugeGroup.adj (ContinuousLinearMap.id ℝ _) ?_ ?_ ?_
  · intro v
    rw [SpinGaugeGroup.dLie_rot, SpinGaugeGroup.dLie_adj]
    rfl
  · simp only [Equation.conn, push_rot_joinConn]
    exact Bundle.ConnectionFamilyAt.mixedConnection (hq.alpha t x (Set.mem_univ x))
  · simp only [Equation.conn, push_adj_joinConn]
    exact (hc t x).1

omit [TopologicalSpace X] [Space X] [Model X (Rn 4)] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless
    X] [CompactSpace X] in
private theorem push_inRep : B.push inRep = B.selfDualForms.sum B.positiveSpinors := rfl

-- Read off F⁺ from smoothness of the monopole map, adding back the curvature prescription.
omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] [CompactSpace X] in
private theorem mixedSection_input
    (hB : B.Regular ⊤) (hq : Equation.RegularFamily B.rotationBundle q)
    {t : T} {x : X} (hc : B.MixedConfig ⊤ (m+1) c t x) :
    (B.push inRep).MixedSection ⊤ m (fun p => input (q p) B (c p)) t x := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  have hv : B.positiveSpinors.MixedSection ⊤ m (fun p => (c p).v) t x :=
    hc.2.lower (Nat.le_succ m)
  have hrx : B.selfDualForms.MixedSection ⊤ m (fun p x => (q p).prescription x ((c p).v x)) t x := by
    refine Bundle.MixedSection.postFam (h := fun p => (q p).prescription) hv ?_
    rw [top_add]
    exact Prescription.SmoothEquivariantOn.smooth_comb (B := B.pull Prod.snd) hq.prescription (t,x) (Set.mem_univ x)
  have hF : B.selfDualForms.MixedSection ⊤ m (fun p => (q p).Fplus B (c p).A) t x := by
    have he : (fun p x => ((q p).operator B (c p) x).1 + (q p).prescription x ((c p).v x))
        = (fun p => (q p).Fplus B (c p).A) :=
      funext fun p => funext fun x => sub_add_cancel ((q p).Fplus B (c p).A x) _
    rw [← he]
    exact (Bundle.MixedSectionWithin.fst (b := B.selfDualForms) (c := B.negativeSpinors) (Gauge.mixedSection_op B m hq hc)).add hrx
  rw [push_inRep]
  exact Bundle.MixedSectionWithin.prodMk hF hv

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] [CompactSpace X] in
private theorem mixedSection_rhs (s : IteratedProbe B.rotationBundle)
    (hB : B.Regular ⊤) (hq : Equation.RegularFamily B.rotationBundle q)
    {t : T} {x : X} (hc : B.MixedConfig ⊤ (m+1) c t x)
    {u : T → X → AuxiliaryFiber} (hu : (uBundle B).MixedSection ⊤ (m+2) u t x) :
    (uBundle B).MixedSection ⊤ m
      (fun p x => s.rhs x (input (q p) B (c p) x, u p x)) t x := by
  refine Bundle.MixedSectionWithin.post (h := s.rhs)
    (Bundle.MixedSectionWithin.prodMk (mixedSection_input hB hq hc) (hu.lower (Nat.le_add_right m 2))) ?_
  rw [top_add]
  exact Prescription.SmoothEquivariantOn.smooth_comb (B := B) s.rhs_good x (Set.mem_univ x)

end Families

omit [MeasurableSpace X] [BorelSpace X] in
public theorem IteratedProbe.mixedSection_eval (s : IteratedProbe P)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    {q : T → Equation X} {c : T → Configuration X}
    (hq : Equation.RegularFamily P q) (hc : ∀ t x, B.MixedConfig ⊤ (m+1) c t x)
    (t : T) (x : X) :
    (uBundle B).MixedSection ⊤ (m+2) (fun p => s.eval (q p) B (c p)) t x := by
  subst P
  induction s generalizing t x with
  | start ε f =>
    simp only [IteratedProbe.eval]
    refine R_mix (g := fun p => (q p).metric) norm_uRep hB (metric_fam hq)
      (cmix_conn hB hq hc) ε.property ?_ t x
    exact fun t x => mixedSection_rhs (.start ε f) hB hq (hc t x) Bundle.MixedSectionWithin.zero
  | more ε a s ih =>
    simp only [IteratedProbe.eval]
    refine R_mix (g := fun p => (q p).metric) norm_uRep hB (metric_fam hq)
      (cmix_conn hB hq hc) ε.property ?_ t x
    exact fun t x => mixedSection_rhs (.more ε a s) hB hq (hc t x) (ih t x)

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] [CompactSpace X] in
private theorem mixedSection_many {ι : Type} [Fintype ι] {t : T} {x : X}
    {u : T → X → ProbeTuple ι}
    (hu : ∀ i, (uBundle B).MixedSection ⊤ m (fun p y => u p y i) t x) :
    (B.push (manyRep ι)).MixedSection ⊤ m u t x := by
  -- Work in frames.
  let f := fun p y => (manyRep ι (B.frame x y)).symm (u p y)
  change MixedRegularityWithin ⊤ m f Set.univ t x
  have h : MixedRegularityWithin ⊤ m (fun p y => ProbeTuple.equiv (f p y)) Set.univ t x := by
    refine MixedRegularityWithin.pi fun i => ?_
    simp only [f, ProbeTuple.equiv_apply, manyRep_symm_apply]
    exact hu i
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using
    h.post (Smooth.of_contDiff (ProbeTuple.equiv (ι := ι)).symm.contDiff _)

omit [MeasurableSpace X] [BorelSpace X] in
public theorem Source.mixedSection_eval (s : Source P)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    {q : T → Equation X} {c : T → Configuration X}
    (hq : Equation.RegularFamily P q) (hc : ∀ t x, B.MixedConfig ⊤ (m+1) c t x)
    (t : T) (x : X) :
    B.equationTarget.MixedSection ⊤ (m+1) (fun p => s.eval (q p) B (c p)) t x := by
  subst P
  have hz : (B.push (manyRep (↥s.seeds))).MixedSection ⊤ (m+1)
      (fun p y => ProbeTuple.mk (fun i => i.val.eval (q p) B (c p) y)) t x := by
    refine mixedSection_many fun i => ?_
    simp only [ProbeTuple.mk_apply]
    exact Bundle.MixedSectionWithin.lower (IteratedProbe.mixedSection_eval i.val hB rfl hq hc t x) (Nat.le_succ _)
  refine Bundle.MixedSectionWithin.post (h := s.finish.f) (Bundle.MixedSectionWithin.prodMk (hc t x).2 hz) ?_
  rw [top_add]
  exact Prescription.SmoothEquivariantOn.smooth_comb (B := B) s.finish.regular_output x (Set.mem_univ x)

/-! ## Single configurations and equation -/

section

omit [MeasurableSpace X] [BorelSpace X]

public theorem IteratedProbe.sobolev_eval (s : IteratedProbe P)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    (hq : q.RegularBackground P) (hc : SobolevConfig B (m+1) c) :
    (uBundle B).SobolevSection (m+2) (s.eval q B c) := by
  subst P
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  exact (Bundle.sob_iff (hB.push uRep)).mpr fun x =>
    IteratedProbe.mixedSection_eval (c := fun _ => c) s hB rfl (hq.regularFamily_aux (T := ℝ) (hB.push SpinGaugeGroup.rot))
      (fun _ _ => hc.xMixW) 0 x

public theorem IteratedProbe.smoothSection_eval (s : IteratedProbe P)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    (hq : q.RegularBackground P) (hc : B.SmoothConfig ⊤ c) :
    (uBundle B).SmoothSection ⊤ (s.eval q B c) := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  refine Bundle.smoothSection_of_sob (hB.push uRep) 18 fun k hk => ?_
  have : HighOrder (k-2) := ⟨by omega⟩
  rw [show k = (k-2) + 2 by omega]
  exact IteratedProbe.sobolev_eval s hB hr hq (sobolevConfig_of_xSm hc)

public theorem Source.sobolev_eval (s : Source P)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    (hq : q.RegularBackground P) (hc : SobolevConfig B (m+1) c) :
    B.equationTarget.SobolevSection (m+1) (s.eval q B c) := by
  subst P
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  exact (Bundle.sob_iff (hB.push SpinGaugeGroup.out)).mpr fun x =>
    Source.mixedSection_eval (c := fun _ => c) s hB rfl (hq.regularFamily_aux (T := ℝ) (hB.push SpinGaugeGroup.rot))
      (fun _ _ => hc.xMixW) 0 x

public theorem Source.smoothSection_eval (s : Source P)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    (hq : q.RegularBackground P) (hc : B.SmoothConfig ⊤ c) :
    B.equationTarget.SmoothSection ⊤ (s.eval q B c) := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  refine Bundle.smoothSection_of_sob (hB.push SpinGaugeGroup.out) 17 fun k hk => ?_
  have : HighOrder (k-1) := ⟨by omega⟩
  rw [show k = (k-1) + 1 by omega]
  exact Source.sobolev_eval s hB hr hq (sobolevConfig_of_xSm hc)

public theorem IteratedProbe.c2_eval (s : IteratedProbe P)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    (hq : q.RegularBackground P) (hc : SobolevConfig B (m+1) c) :
    (uBundle B).SmoothSection 2 (s.eval q B c) := by
  refine (IteratedProbe.sobolev_eval s hB hr hq hc).smoothSection (hB.push uRep) ?_
  have := high_order m
  exact_mod_cast show 2+4 ≤ m+2 by omega

public theorem IteratedProbe.helm_eval (s : IteratedProbe P)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    (hq : q.RegularBackground P) (hc : SobolevConfig B (m+1) c) :
    Helmholtz (uBundle B) q.metric (uConn q c) s.scale (s.eval q B c) =
      fun x => s.rhs x (input q B c x, s.tail.eval q B c x) := by
  subst P
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  have hq' := hq.regularFamily_aux (T := ℝ) (hB.push SpinGaugeGroup.rot)
  have hc' : ∀ (t : ℝ) x, B.MixedConfig ⊤ (m+1) (fun _ => c) t x := fun _ _ => hc.xMixW
  have ha : B.SobolevConnection (m+1) (q.conn c.A) := cmix_conn hB hq' hc' 0
  rw [IteratedProbe.eval_eq]
  refine (R_solution norm_uRep hB (metric_smooth hq) ha s.eps_pos ?_).2
  refine (Bundle.sob_iff (hB.push uRep)).mpr fun x => ?_
  exact mixedSection_rhs s hB hq' (hc' 0 x) (IteratedProbe.mixedSection_eval s.tail hB rfl hq' hc' 0 x)

public theorem IteratedProbe.helm_eval_smooth (s : IteratedProbe P)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    (hq : q.RegularBackground P) (hc : B.SmoothConfig ⊤ c) :
    Helmholtz (uBundle B) q.metric (uConn q c) s.scale (s.eval q B c) =
      fun x => s.rhs x (input q B c x, s.tail.eval q B c x) := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  exact IteratedProbe.helm_eval (m := 0+16) s hB hr hq (sobolevConfig_of_xSm hc)

end

/-! ## Equivariance -/

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] in
private theorem input_act
    (hB : B.Regular ⊤) (hB' : B'.Regular ⊤)
    (hc : B.SmoothConfig 1 c)
    {k : X → SpinGaugeGroup} (hk : B.SmoothBundleMap B' 2 k) (hv : ∀ x, SpinGaugeGroup.rot (k x) = 1)
    (x : X) :
    input q B' (B.act B' k c) x = inRep (k x) (input q B c x) := by
  refine Prod.ext ?_ rfl
  exact Equation.FplusWithin_gaugeW (Set.mem_univ x) uniqueDiffOnLeaves_univ (Equation.vertical_θ (q := q) (hv x))
    ((hB x).of_le le_top) ((hB' x).of_le le_top) (hk x) (hc.A x)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
public theorem IteratedProbe.eval_act (s : IteratedProbe P)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    (hq : q.RegularBackground P) (hc : B.SmoothConfig 1 c)
    (hB' : B'.Regular ⊤) (hr' : B'.rotationBundle = P)
    {k : X → SpinGaugeGroup} (hk : B.SmoothBundleMap B' 2 k)
    (hv : ∀ x, SpinGaugeGroup.rot (k x) = 1) :
    s.eval q B' (B.act B' k c) =
      fun x => uRep (k x) (s.eval q B c x) := by
  have he : q.conn (B.act B' k c).A = B.gauge B' k (q.conn c.A) :=
    (Bundle.gauge_joinConn_fixed (hr.trans hr'.symm) ⟨hk.of_le (by decide), hv⟩ q.rotationConnection c.A).symm
  have step (ε : {ε : ℝ // 0 < ε}) {f f' : X → AuxiliaryFiber}
      (hf : ∀ x, f' x = uRep (k x) (f x)) :
      resolvent (uBundle B') q.metric (uConn q (B.act B' k c)) ε f' =
        fun x => uRep (k x) (resolvent (uBundle B) q.metric (uConn q c) ε f x) := by
    rw [uConn, he, funext hf]
    exact R_gauge norm_uRep hB (metric_smooth hq) (conn_smooth hB hr hq hc) ε.property.le hB' hk f
  induction s with
  | start ε f =>
    simp only [IteratedProbe.eval]
    refine step ε fun x => ?_
    rw [input_act hB hB' hc hk hv]
    exact (f.regular_source.eqv x (Set.mem_univ x)).comb _ (hv x) _
  | more ε a s ih =>
    simp only [IteratedProbe.eval]
    refine step ε fun x => ?_
    rw [ih, map_smul]

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
public theorem Source.eval_act (s : Source P)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    (hq : q.RegularBackground P) (hc : B.SmoothConfig 1 c)
    (hB' : B'.Regular ⊤) (hr' : B'.rotationBundle = P)
    {k : X → SpinGaugeGroup} (hk : B.SmoothBundleMap B' 2 k)
    (hv : ∀ x, SpinGaugeGroup.rot (k x) = 1) :
    s.eval q B' (B.act B' k c) =
      fun x => SpinGaugeGroup.out (k x) (s.eval q B c x) := by
  funext x
  simp only [Source.eval]
  refine Eq.trans ?_ ((s.finish.regular_output.eqv x (Set.mem_univ x)).comb (k x) (hv x) _)
  refine congrArg (s.finish.f x) (Prod.ext rfl ?_)
  rw [finishRep_apply]
  refine ProbeTuple.ext fun i => ?_
  simp only [ProbeTuple.mk_apply, manyRep_apply]
  exact congrFun (IteratedProbe.eval_act i.val hB hr hq hc hB' hr' hk hv) x

end Yamabe.Continuation.ResolventProbe

end OAI
