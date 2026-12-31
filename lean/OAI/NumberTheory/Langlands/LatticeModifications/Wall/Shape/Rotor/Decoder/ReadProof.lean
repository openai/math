module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Reading
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Decoder
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Fog

/-!
# Rotation transport of readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
open Canal
open _root_.CategoryTheory AG Space
variable {R : Roster} {S : Shape R} (r : S.Rotor)

namespace Decoder
variable {r} (d : r.Decoder) [Subsingleton R.I]
variable {O : Layer S} {D} (p : Reading D O)

lemma star {A : R.Alg} [PerfectRing A R.p] (x : Inspector r.dst A) :
    (Canal.wheel r).current.star (d.pull x) x := by
  refine ⟨(r.matrix_right _ x.x).symm, ?_⟩
  by_cases h : Dark x
  · refine .inr ⟨?_,h⟩
    rintro ⟨a,e⟩
    obtain ⟨c,rfl⟩ := d.onto a
    exact h ⟨c, (d.halo c).matrix.trans ((congrArg _ e).trans (r.matrix_right _ x.x))⟩
  obtain ⟨c,rfl⟩ := bright x h
  exact .inl ⟨_,_, d.halo c, d.pull_badge c, rfl⟩

lemma base {A} (x : Inspector r.dst A) (y : O.sp A) :
    (r.layer O).spBase.app y = (r.dst.forget le_top).app x.x ↔
    O.spBase.app y = (S.forget le_top).app (d.pull x).x := by
  change (r.matrix _).app (O.spBase.app y) = _ ↔
    O.spBase.app y = (S.forget le_top).app ((r.symm.matrix ⊤).app x.x)
  constructor
  · intro e
    exact (r.matrix_left _ _).symm.trans ((congrArg _ e).trans (r.symm.matrix_forget ..))
  · intro e
    rw [e, r.matrix_forget, matrix_right]
    rfl

lemma reframe {A} (x : Inspector r.dst A) (a : r.dst.Actor ⊤ A) (h : Actor.Fits a 0)
    (y : O.sp A) (e : O.spBase.app y = (S.forget le_top).app (d.pull x).x) :
    (r.layer O).spAct.act _ y (h.lower le_top) =
    O.spAct.act _ y ((r.symm.zero_fits h x.x).lower le_top) := by
  have w := (d.base x y).mpr e
  exact Subtype.ext (O.lift_congr r.symm.input_zero
    ((congrArg (fun z => r.symm.actor z _) w).trans (r.symm.actor_lower ..)) rfl)

def read : Reading D (r.layer O) where
  pick x := p.pick (d.pull x)
  base x b := (d.base x _).mpr (p.base _ b)
  map f x b := (p.map f _ b).trans (congrArg (fun z => p.pick z b) (d.map_pull ..))
  reframe x b a h := by
    rw [d.pull_act]
    exact (d.reframe x a h _ (p.base _ b)).trans (p.reframe ..)
  shift x b j := by rw [d.pull_smul, p.shift]
  lc x y := p.lc _ y
  surj x y e := p.surj _ _ ((d.base x _).mp e)

include d in
lemma reads : ∃ q, r.ReadsBack p q :=
  ⟨d.read p, fun _ _ x => ⟨_, d.star x, fun _ => rfl⟩⟩

end Decoder

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
