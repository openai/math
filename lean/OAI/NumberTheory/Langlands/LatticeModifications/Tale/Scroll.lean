module
public import OAI.NumberTheory.Langlands.LatticeModifications.Unit
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Threaded
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Fresh
import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Lift
import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Scene
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue.Plays.Steps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.RivetTest
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Pilot
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue.Plays.Shanty

/-! # Lifting through hedge clones -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tale
open PIT DG _root_.CategoryTheory Bench.Thread Filter
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Rollout.Tools] [CanvasLaw]

section
variable {I D D' ι : Type} [AddCommGroup D] [AddCommGroup D']
  {M : Machine I} {R : M.Revision}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A] {U : UFrame I}
  {s : Bench.Setting U M.bench}
  {f : Folio M D ι} {f' : Folio (M.revise R) D' ι}
  {c : s.Tinsel A} {L : Lab ι} {m : Seal.Mode}
  {a : Pan f L m c} {b : Pan f' L m c}
  (j : (pin f U).hedge.Includes (pin f' U).hedge)
  (k : (relief (pin f U).eff).Map (relief (pin f' U).eff))

local notation "F" => pin f U
local notation "F'" => pin f' U
local notation "J" => j.graph.box k

variable (pa : a.Ready) (pb : b.Ready)

include pa in
private lemma rivet : Rivet ((F).gen L m) := by
  obtain ⟨_,h⟩ := pa.valid.choose_spec.scan m
  exact Folio.Liner.rivet pa.plays.liner h

omit [CanvasLaw] in
include pa in
private lemma dances : a.cue.Waltz :=
  pa.plays.waltz pa.valid.choose_spec.tail

include pa pb

private lemma last (x) :
    (F').line L m ((J).map (pa.plays.op.last x)) =
      (F').line L m (pb.plays.op.last ((J).obj x)) :=
  (rivet pb).same (j.covers.mono fun _ t => ((Car.Twin.pure _ t _).regrade _).clone_eq)

private lemma join (x t u) :
    (F').line L m ((J).map (pa.plays.op.join x t u)) =
      (F').line L m (pb.plays.op.join ((J).obj x) t u) :=
  (rivet pb).same (j.covers.mono fun _ h => ((Car.Twin.pure _ h _).regrade _).clone_eq)

private lemma horizontal {x y} (r : (F).seeds.edge x y) (t) :
    (F').line L m ((J).map (pa.plays.op.carriage.edge r t)) =
      (F').line L m (pb.plays.op.carriage.edge ((J).map r) t) := by
  cases r with
  | vertical => rfl
  | @horizontal x y g d =>
    exact (rivet pb).same ((j.twin x.2 y.2 g.shoot).mono fun i h =>
      (h.whiskR (t.1 i)).clone_eq)

private lemma loads (x t u) (f : Bench.Thread.Arr t u) (hf hf') :
    (F').line L m ((J).map (pa.plays.op.clear.load x t u f hf)) =
      (F').line L m (pb.plays.op.clear.load ((J).obj x) t u f hf') :=
  (rivet pb).same (j.covers.mono fun _ h => ((Car.Twin.pure _ h _).regrade _).clone_eq)

private lemma matched : Matched a b j k where
  smooth := smooth_of j k pa pb fun x _ _ g =>
    ⟨_,(c.vault.bank _).map g,a.cue.sees_passive x g,b.cue.sees_passive _ g⟩
  edge e t :=
    ⟨_,(dances pa).spin e t,
      ((dances pb).spin ((J).map e) t).trans
        (congrArg (_ ≫ₐ ·) (horizontal j k pa pb e t).symm)⟩
  link := by
    rintro x t u l r ⟨g,hg,ha,hb⟩
    have good : c.Good := pa.plays.good
    obtain ⟨f,hf,rfl⟩ := good.clear.lift (bank pa) hg
    have hf' : Supported (F').hedge.region f :=
      (hf.and j.region).mono fun i h => h.1.mono h.2
    exact ⟨_,pa.plays.sit_load x f hf ha ((dances pa).live _),
      (pb.plays.sit_load _ f hf' hb ((dances pb).live _)).trans
        (congrArg (_ ≫ₐ ·) (loads j k pa pb x t u f hf hf').symm)⟩

end

public theorem scroll : API where
  transfer g _ pa pb := (matched _ _ pa pb).lift g pa pb

public theorem leaf : Golden where
  steps v h := h.steps v
  unital pa pb h x :=
    h.last x (pa.plays.steps pa.valid) (pb.plays.steps pb.valid) (last _ _ pa pb x)

public theorem threaded : Threaded :=
  fun pa pb h x t u =>
    h.join x t u (pa.plays.steps pa.valid) (pb.plays.steps pb.valid) (join _ _ pa pb x t u)

end OAI.NumberTheory.Langlands.LatticeModifications.Tale
