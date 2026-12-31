module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quake
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsFrob

/-!
# Single-quake recuts

Same side (possibly as occurring in another pair) and one rotation. The
latter moves the last leg to the beginning. Only the data on the selected
sides matter. In applications to stations one can in particular drop a
side first, then rotate the remaining single side.

`Quake.Ident x y` and `Quake.Rolls i x y` record the relation of strings
across these changes. These are lattice identities, so they don't rely on
any particular transport code. In the legal cases they are both ways total
and single-valued.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

namespace QuakeShape

structure Rotate (θ : Equiv.Perm S.Emb) (i : S.Leg)
    (a : S.QuakeShape) (s : Bool) (b : S.QuakeShape) (t : Bool) : Prop where
  order : ∃ m, a.order s = m ++ [i] ∧ b.order t = i :: m
  step_i : b.step i = (a.step i).map θ
  step_leg : ∀ j, j ≠ i → b.step j = a.step j

end QuakeShape

namespace Scope.Quake

structure Same (q : l.Quake) (s : Bool) (q' : l.Quake) (t : Bool) : Prop where
  order : q.shape.order s = q'.shape.order t
  step : q.shape.step = q'.shape.step
  tag : q.tag = q'.tag

structure Rotate (i : S.Leg) (q : l.Quake) (s : Bool) (q' : l.Quake) (t : Bool) : Prop where
  shape : QuakeShape.Rotate l.perm i q.shape s q'.shape t
  tag_i : q'.tag (.inl i) = Tag.F 1 (q.tag (.inl i))
  tag_leg : ∀ j, j ≠ i → q'.tag (.inl j) = q.tag (.inl j)
  tag_aux : ∀ j, q'.tag (.inr j) = q.tag (.inr j)

noncomputable section

variable {q q' : l.Quake} {s t : Bool}

abbrev inlet (x : q.String s) (j : S.Leg) :=
  x.lat ((q.arr s).legEquiv.symm j).castSucc

abbrev outlet (x : q.String s) (j : S.Leg) :=
  x.lat ((q.arr s).legEquiv.symm j).succ

structure Ident (x : q.String s) (y : q'.String t) : Prop where
  lat : ∀ (i : (q.profile s).Vertex) (j : (q'.profile t).Vertex), i.val = j.val → x.lat i = y.lat j
  aux : ∀ j, x.aux j = y.aux j

structure Rolls (i : S.Leg) (x : q.String s) (y : q'.String t) : Prop where
  prev_i : inlet y i = (q.tags s).twist (inlet x i)
  post_i : outlet y i = (q.tags s).twist (outlet x i)
  prev_leg : ∀ j, j ≠ i → inlet y j = inlet x j
  post_leg : ∀ j, j ≠ i → outlet y j = outlet x j
  aux : ∀ j, y.aux j = x.aux j

end

end Scope.Quake

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
