module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Beacon
public import OAI.NumberTheory.Langlands.Calibration.FlashAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Spark
import OAI.NumberTheory.Langlands.Calibration.Directions
import OAI.NumberTheory.Langlands.PairTransport
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Pilot
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Chain
import OAI.NumberTheory.Langlands.Stock.Step.RoteStep
import OAI.NumberTheory.Langlands.ActionA.RestrictCoherent
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.ActionA.InternalBasic
import OAI.NumberTheory.Langlands.FunctorStrict

/-! # Through the nozzle -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG Calibration Emission Supply PIT

variable {H : Ac.{0}} [Tensor H] [Abel H] [Measured H]

lemma widen {N E : Ac.{0}} [Tensor N] [Abel N] [Measured N] [Abel E] [Measured E]
    {S : ActionA E H} {i : TFun N H} (r : (S.restrict i).IsRealizable) (hc : i.HC) :
    S.IsRealizable := by
  have t : Law.internal S (S.restrict i).law.rk = S.law :=
    funext (fun _ => (S.restrict i).law_rk _)
  rw [ActionA.IsRealizable, ← t]
  exact (hc r.compatible).realizable

variable [Serre.Available.{0}] [Db.Law]

open _root_.CategoryTheory

set_option backward.isDefEq.lazyProjDelta false

section
variable {I : Type} {U : UFrame I}
  {f : Starlight} {F : Face} {m : f.records I}
  {O : Objective (f.years I) U F m} {g : Focus O}
  {e : Spool f U} (k : Mount e g) (r : Lens g) {a : O.Scope} (u : a.Open)
  {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
  {band : (r.album a).Band p} {b : Budget}
  [Law.PortCriterion]

lemma nozzle_ok {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    {i : TFun N H} {j : TFun H f.H} {P : Price O.C}
    (h : Greeting (i.seq j)) (hc : i.HC) (fit : (band.raster.screen b).Projects P) :
    (nozzle k r u band b P j).engine.Good where
  projects := fit
  length := ((k.setup r u).shared.scale.len_eq _).trans (len_tUnit _)
  coherent := k.showpiece.coherent.restrict _
  coeffCoh := e.z.coherent.restrict _
  real := by
    refine widen ?_ hc
    change ((ActionA.restrict _ (j.seq (U.rankedDiagT f.H))).restrict i).IsRealizable
    rw [restrict_restrict, ← TFun.seq_assoc]
    exact (e.step.rote _ (fun _ => h.rote)).real e.z e.step.stock.essSurj
  -- Same as Trailer `Trailer.ready`
  exact x := by
    let t := k.showpiece.restrict (j.seq (U.rankedDiagT f.H))
    change TriCat.Exact ((k.invite j).right x).untri
    intro X Y Z g h tri
    have map {X Y : O.C} (g : X ⟶ Y) :
        ((k.invite j).right x).untri.map g = (t.actor x).h.map g :=
      t.actor_map x (O.C.packMor g)
    rw [map, map]
    exact (t.actor x).exact tri

end

variable (H)

public theorem beacon [Law.PortCriterion] [Law.Calc] [Price.Deformation]
    (ignite : ∀ {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
      [TensorMeasured N] [AllLengths N], Law.JoinPrinciple N → FlashAPI N ∧ LocalAPI N) :
    Beacon H where
  validate := by
    intro I U f F m O g e k r a u ι _ dims p band b N _ _ _ _ _ i j
      cur live greet hc z hz P V fit
    obtain ⟨reg, lit⟩ := live greet k.toCamera
    obtain ⟨_, _⟩ := ignite greet.join
    have chain : (k.invite j).restrict i = k.invite (i.seq j) := by
      rw [Camera.invite, Camera.invite, restrict_restrict, TFun.seq_assoc]
    refine ⟨⟨nozzle_ok k r u greet hc fit, cur, ?_⟩, ?_⟩
    · intro ψ mem cost
      change Spark (k.invite j) _ _
      refine Spark.hc ?_ hc
      rw [chain]
      exact FlashAPI.spark (k.showpiece.restrict _) reg (k.scale greet hz) (lit z hz) mem cost
    · intro cp ψ mem cost
      obtain ⟨Q, err, disp, m, probe, h⟩ :=
        ignitePlus_perturb reg (lit z hz) cp mem (vector_of_dir mem).charge cost
      refine ⟨Q, err, disp, m, Probe.hc ?_ hc, h⟩
      rwa [chain]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
