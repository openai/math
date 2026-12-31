module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeRecut

/-!
# Rotating a scan

API separate from HaveTrajectory for import stability.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Digit

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

namespace FieldSetup.Scope

structure Swivel (l : S.Scope p) : Prop where
  same {q q' : l.Quake} {s t}
      (hs : q.Same s q' t)
      {x : q.Site s} {y : q'.Site t}
      (hi : Quake.Ident x.string y.string)
      (he : x.label = y.label)
      (d b j) :
    (x.path d b j).Fully (y.path d b j) 1
  rotate {q q' : l.Quake} {s t i}
      (hs : Quake.Rotate i q s q' t)
      {x : q.Site s} {y : q'.Site t}
      (hi : Quake.Rolls i x.string y.string)
      (he : x.label = y.label)
      {u w : S.clock.Color}
      (hw : ∀ k, w k = u k - if k.fst = Sum.inl i then logP p else 0)
      {v : S.clock.Variant}
      (hr : Cursor.Ready (q.arr s) p (S.dial u v))
      (hr' : Cursor.Ready (q'.arr t) p (S.dial w v))
      (b j) :
    (x.path (S.dial u v) b j).Fully (y.path (S.dial w v) b j) 1

end FieldSetup.Scope

class HaveSwivel : Prop where
  laws {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} (l : S.Scope p) : l.Swivel

lemma FieldSetup.Scope.swivel [HaveSwivel] (l : S.Scope p) :
    l.Swivel := HaveSwivel.laws l

end OAI.NumberTheory.Langlands.LatticeModifications
