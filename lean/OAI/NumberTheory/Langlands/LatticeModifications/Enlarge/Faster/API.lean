module

public import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.Act
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Wick
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Ignited
public import OAI.NumberTheory.Langlands.TFun.Coeff
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.Calibration.FlashAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Spark
import OAI.NumberTheory.Langlands.PairTransport
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Chain
import OAI.NumberTheory.Langlands.ActionA.InternalBasic

/-!
# Credentials before a comparison to a faster enlarged system

Paper 4, `pairing`, Situation `pair:system`. A measurement system is
to be used as a faster system. Here it is equipped with a Stage Right
actor. This file supplies credentials even before receiving an
accelerated comparison to it. It does not address stationary formation of
the system or actor, authenticity of inputs, or application to accelerated
comparisons.

Same argument through HC as in `Beacon` (Era stations). Given
`Eligible` and actor on the chosen venue:

* The action of measuring wires M on the active coefficients is realizable.
  Together with `path_matrix` this serves the path matrix rank hypothesis.
* The device made from this actor along with a chosen priced grid has
  `Wick` (and `Rekindling` at complete price) in the neutral N directions.

Closure at `Closure`, `provision` (see that file).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Faster

open CategoryTheory.Langlands
open Pair StageRight DG Calibration
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {A M N : Ac.{0}} [Tensor A] [Abel A] [Measured A]
    {S : Store} {W : Stock A S} [Tensor M] [Abel M] [Measured M]

@[expose] public section

-- Compare `../../Smoke/Window`.
lemma measured_restrict {E : Ac.{0}} [Abel E] [Measured E] {t : ActionA E A}
    (h : t.IsMeasured) {d : TFun M A} (hd : d.Scales 1) :
    (t.restrict d).IsMeasured where
  left_exact x := hd.exact.seq (h.left_exact x)
  right_exact a := by
    let b : AI ((t.restrict d).right a) (t.right (d a)) :=
      ⟨fun _ => IsoA.refl _, fun {x y} f => by
        change t.map f (d.map (aid a)) ≫ₐ aid _ = aid _ ≫ₐ t.map f (aid (d a))
        rw [Mor.seq_aid, Mor.aid_seq, AF.map_aid]⟩
    exact (h.right_exact _).of_iso b.symm
  len_mul x a :=
    (h.len_mul x (d a)).trans (congrArg _ (hd.len_eq a))

-- Compare `../../Smoke/Window`.
lemma measured_stock [TensorMeasured A] (z : W.A.Zoom (len A))
    (scale : W.F.Scales 1) (surj : W.F.EssSurj) :
    z.act.IsMeasured where
  right_exact a := (z.scales a).exact
  len_mul x a := ((z.scales a).len_mul x).trans (mul_comm ..)
  left_exact x := by
    obtain ⟨w, ⟨i⟩⟩ := surj x
    let b : AI (z.act.left x) ((tLeft w).seq W.F) := {
      app a := (z.act.iso i.symm (.refl a)).trans (z.zip.move w a)
      natural {a b} f := by
        have t := z.zip.natural (aid w) f
        rw [W.F.map_aid] at t
        change z.act.map (aid x) f ≫ₐ z.act.map i.inv (aid b) ≫ₐ _
          = (z.act.map i.inv (aid a) ≫ₐ _) ≫ₐ W.F.map (w ◁ₐ f)
        erw [Mor.seq_assoc, ← t, ← Mor.seq_assoc, ← z.act.map_seq,
          ← Mor.seq_assoc, ← z.act.map_seq, Mor.aid_seq, Mor.seq_aid, Mor.seq_aid, Mor.aid_seq]
    }
    exact ((TensorExact.tLeft_exact w).seq scale.exact).of_iso b.symm

variable [Db.Law]
    {ι : Type} {U : Studio ι} {J : Graph} {j : J.Map U.seed}
    {L : Lab ι} {m : Seal.Mode} {r : Rig W j} {z : W.A.Zoom (len A)}
    {s : r.Start L m} {k : Key z} (P : Player s k)

local notation "V" => Scene.sec (U.stage L) m

/-- Device using a box comparison for this Player and viewing it via d. -/
abbrev device {f : Format} (d : TFun M A) (price : Price (V).C.triCat)
    (screen : Screen f (V).C.triCat W.C) (box : P.act.ModData z.act (screen.view f.box))
    (w : (V).C.triCat.ac) : Device M f (V).C.triCat where
  price := price
  coeff := W.C
  action := P.act.restrict d
  coeffAction := z.act.restrict d
  screen := screen
  boxData := (box.promote.restrict d).toModData
  seed := w
  one := W.F (tUnit A)

variable [Tensor N] [Abel N] [Measured N] [TensorMeasured N] [AllLengths N]
    [TensorMeasured A] (i : TFun N M) (d : TFun M A)

structure Eligible (W : Stock A S) (i : TFun N M) (d : TFun M A) : Prop where
  current : Current M
  joint : Law.JoinPrinciple N
  hc : i.HC
  rote : W.A.Rote (i.seq d)
  length : ∀ n, len A ((i.seq d) n) = len N n
  invitation : d.Scales 1

structure Credentials : Prop where
  measured : (z.act.restrict d).IsMeasured
  realizes : (z.act.restrict d).IsRealizable
  regular : Regular (P.act.restrict (i.seq d))
  lit : ∀ u ∈ L.tube, Lit (P.act.restrict (i.seq d)) ((V).P.price u)
  fire : ∀ u ∈ L.tube,
    let p := (V).P.price u
    let v := dir (P.act.restrict (i.seq d)) p
    (p.Complete → Rekindling (P.act.restrict d) p v) ∧
      ∀ {f : Format} (screen : Screen f (V).C.triCat W.C),
      screen.Projects p → ∀ box w,
        Wick (device P d p screen box w) v

def Service (W : Stock A S) (i : TFun N M) (d : TFun M A) : Prop :=
  ∀ {ι : Type} {U : Studio ι} {J : Graph} {j : J.Map U.seed}
    {L : Lab ι} {m : Seal.Mode} {r : Rig W j} {z : W.A.Zoom (len A)}
    {s : r.Start L m} {k : Key z} (P : Player s k), P.Act → Credentials P i d

end

/- Proof -/

-- Compare `Pair.Illum.beacon`.
public theorem interim [Db.Law] [Tensor N] [Abel N] [Measured N]
    [TensorMeasured N] [AllLengths N] [TensorMeasured A]
    [Law.PortCriterion] [Law.Calc] [Price.Deformation]
    {i : TFun N M} {d : TFun M A}
    (h : Eligible W i d) (scale : W.F.Scales 1) (surj : W.F.EssSurj)
    [FlashAPI N] [LocalAPI N] :
    Service W i d := by
  intro ι U J j L m r z s k P actor
  obtain ⟨reg, lit⟩ := actor.lit h.joint _ h.length h.rote
  have real : (z.act.restrict d).IsRealizable := by
    have r0 : ((z.act.restrict d).restrict i).IsRealizable := by
      rw [Illum.restrict_restrict]
      exact h.rote.real z surj
    let t := z.act.restrict d
    have e : Law.internal t (t.restrict i).law.rk = t.law :=
      funext fun _ => (t.restrict i).law_rk _
    rw [ActionA.IsRealizable, ← e]
    exact (h.hc r0.compatible).realizable
  refine ⟨measured_restrict (measured_stock z scale surj) h.invitation,
    real, reg, lit, ?_⟩
  intro u hu p v
  constructor
  · intro cp ψ mem cost
    obtain ⟨q, err, disp, mass, probe, read⟩ :=
      ignitePlus_perturb reg (lit u hu) cp mem (vector_of_dir mem).charge cost
    refine ⟨q, err, disp, mass, Probe.hc ?_ h.hc, read⟩
    rwa [Illum.restrict_restrict]
  intro f screen proj box w
  refine ⟨?_, h.current, ?_⟩
  · refine ⟨proj, (scale.len_eq _).trans (len_tUnit _), P.showpiece.coherent.restrict d,
      z.coherent.restrict d, fun x => ?_, real⟩
    let t := P.showpiece.restrict d
    intro X Y Z a b tri
    have map {X Y} (a : _) :
        ((P.act.restrict d).right x).untri.map (X := X) (Y := Y) a = (t.actor x).h.map a :=
      t.actor_map x _
    rw [map, map]
    exact (t.actor x).exact tri
  · intro ψ mem cost
    change Pair.Spark (P.act.restrict d) p _
    refine Pair.Spark.hc ?_ h.hc
    rw [Illum.restrict_restrict]
    refine FlashAPI.spark (P.showpiece.restrict (i.seq d)) reg (fun a => ?_) (lit u hu) mem cost
    rw [← h.length]
    exact actor.revel.factor _ hu

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Faster
