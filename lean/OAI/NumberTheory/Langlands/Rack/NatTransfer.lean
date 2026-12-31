module

public import OAI.NumberTheory.Langlands.Rack.Transfer

/-!
# Natural transfer maps

We use a transfer property strengthened with a limited naturality
(additive: sum and isomorphisms). This also controls fixed projection
and restriction operations by a graph trick. We **do not** have
naturality for tensor products.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Rack

universe u v

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*}

structure NatTransfer (J : JensenTest Ω) (S : LMS C) where
  map (A) : Transfer J (S A)
  act {A B} (e : Row.Iso A B) {x} (bx : HasBound x) :
    map _ (fun t ↦ S.act e (x t)) = S.act e (map _ x)
  sum {A B} (a : Row.Same A B) {x y} (bx : HasBound x) (by' : HasBound y) :
    map _ (fun t ↦ S.sum a (x t) (y t)) = S.sum a (map _ x) (map _ y)

variable {J : JensenTest Ω} {S : LMS C}

def NatTransfer.Sends (T : NatTransfer J S) (g : Gens S Ω) : Prop :=
  ∀ ⦃A⦄ ⦃x : Ω → S A⦄, In J S g x → T.map A x = x J.center

class NatTransferWorks : Prop where
  exists_sends {C : Ac.{u}} [Tensor C] [Rows C] {Ω : Type v} {J : JensenTest Ω}
      {S : LMS C} {g : Gens S Ω} :
    Joint J S g → ∃ T : NatTransfer J S, T.Sends g

end OAI.NumberTheory.Langlands.Rack
