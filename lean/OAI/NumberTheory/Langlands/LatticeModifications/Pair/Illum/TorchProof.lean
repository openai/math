module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Torch
public import OAI.NumberTheory.Langlands.Calibration.FlashAPI
import OAI.NumberTheory.Langlands.PairTransport
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Pilot
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Chain
import OAI.NumberTheory.Langlands.Stock.Step.RoteStep
import OAI.NumberTheory.Langlands.ActionA.RestrictCoherent
import OAI.NumberTheory.Langlands.DG.Exact

/-! # Wicks: as for Tomorrow, at a single component -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG Calibration Emission Supply PIT
open scoped Ac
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

lemma motor_ok {P : Price O.C} (h : f.Bright) (fit : band.Fits b P) :
    ((k.setup r u).motor band b P).engine.Good where
  projects := fit.projects
  length := ((k.setup r u).shared.scale.len_eq _).trans (len_tUnit _)
  coherent := k.showpiece.coherent.restrict _
  coeffCoh := e.z.coherent.restrict _
  real := (e.step.rote _ (fun _ => h.rote)).real e.z e.step.stock.essSurj
  -- Same as Trailer `Trailer.ready`
  exact x := by
    let t := k.showpiece.restrict (U.rankedDiagT f.H)
    change TriCat.Exact ((k.setup r u).turn.right x).untri
    intro X Y Z g h tri
    have map {X Y : O.C} (g : X ⟶ Y) :
        ((k.setup r u).turn.right x).untri.map g = (t.actor x).h.map g :=
      t.actor_map x (O.C.packMor g)
    rw [map, map]
    exact (t.actor x).exact tri

end

public theorem torch [Law.PortCriterion] [Law.Calc]
    (ignite : ∀ {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
      [TensorMeasured N] [AllLengths N], Law.JoinPrinciple N → FlashAPI N) :
    Torch where
  wick := by
    intro I U f F m O g e k r a u ι _ dims p band b N _ _ _ _ _ j bri live greet hc z hz P fit
    obtain ⟨reg, lit⟩ := live greet k.toCamera
    have := ignite greet.join
    refine ⟨motor_ok k r u bri fit, bri.current, ?_⟩
    intro ψ mem cost
    refine Spark.hc ?_ hc
    change Spark ((k.showpiece.action.restrict _).restrict j) _ _
    rw [restrict_restrict]
    exact FlashAPI.spark (k.showpiece.restrict _) reg (k.scale greet hz) (lit z hz) mem cost

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
