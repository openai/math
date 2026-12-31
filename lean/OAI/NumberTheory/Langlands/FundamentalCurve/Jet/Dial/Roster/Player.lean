module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.ArrayJet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SlotTheorem
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Rig

/-!
# The jet input for a roster
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B B' : Box L} {w : ℝ} {C : R.Bundle} {Y : C.Cut}

structure Player (r : Roster P L G ι) (C : R.Bundle) (Y : C.Cut) where
  ready : r.Ready
  slots (i) : SlotTheorem (r.label i) r.motion.sample
  code : r.motion.sample.Code C Y
  model : TimeGroup G → C.Cut
  model_eq (i : ι) (z) : model z = r.motion.sample.act C z Y
  model_rank (z) : rk (model z) = rk Y
  model_rat (z) : C.Rational (model z)
  model_rd (i : ι) (z) : C.rd (model z) = TimeGroup.scale z * C.rd Y

lemma jet_eq : r.arrayJet B w C Y =
    ((r.mixer B w).amp C).gen.join (fun i => slotJet (r.label i) r.motion.sample B _ C Y) := rfl

namespace Player

variable (h : r.Player C Y)
include h

lemma jet_rational (B w) : (C.tensor (r.S B w)).Rational (r.arrayJet B w C Y) :=
  ((r.mixer B w).amp C).rational fun i => (h.slots i).rational h.code B _

lemma jet_rank (B w) : rk (r.arrayJet B w C Y) = rk Y * (r.S B w).rank := by
  rw [jet_eq, Mixer.rank, (r.mixer B w).rank_total, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h.slots i).rank h.code.core]
  ring

lemma jet_res (le : B' ≤ B) (w) :
    (C.gen ◁ₐ r.restrict B B' w).push (r.arrayJet B w C Y) = r.arrayJet B' w C Y := by
  rw [jet_eq, Mixer.amp_gen, ((r.restrict_has B B' w).left (aid C.gen)).push,
    jet_eq, Mixer.amp_gen]
  exact congrArg _ (funext fun i => (h.slots i).restrict h.code.core le _)

lemma jet_rad {p u} (hp : p ∈ r.motion.retained) (le : u ≤ w) (B) :
    (C.gen ◁ₐ r.radial B p u w).push (r.arrayJet B u C Y) = r.arrayJet B w C Y := by
  rw [jet_eq, Mixer.amp_gen, ((r.radial_has B p u w).left (aid C.gen)).push,
    jet_eq, Mixer.amp_gen]
  exact congrArg _ (funext fun i => ((h.slots i).radix h.code.core
    ((h.ready.phase i).subset hp) (add_le_add_left le _) B).2)

lemma jet_cross {p j a b} (hp : p ∈ r.motion.retained) (k : Cross p j B B' a b) (w) :
    (C.obj ◁ₐ r.cross B B' w p a b).push
      ((P.spec p).spTensor a b C (r.S B w) (r.arrayJet B w C Y)) =
    (P.spec p).spTensor a b C (r.S B' w) (r.arrayJet B' w C Y) := by
  have := h.ready.valid.places.spec hp
  rw [jet_eq, Mixer.spTensor, ((r.cross_has B B' w p a b).left (aid C.obj)).push,
    jet_eq, Mixer.spTensor]
  exact congrArg _ (funext fun i => (h.slots i).cross h.code.core
    ((h.ready.phase i).subset hp) k _)

end Player

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
