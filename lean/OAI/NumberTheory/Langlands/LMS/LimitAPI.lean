module

public import OAI.NumberTheory.Langlands.LMS.Defs
public import OAI.NumberTheory.Langlands.BT.LimitDefs

/-!
# Tight ultralimits — fixed rows

See `BT.Limit` for the basic weak (`Rep`) and strong limit relations.
Use `Resize` on the inputs first if recentering or rescaling.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS

universe u

variable {ι : Type*} {C : Ac} [Tensor C] [Rows C] {t : Bool}

structure Limit (u : Ultrafilter ι) (S : ι → LMS C t) (T : LMS C) where
  row (A) : BT.Limit u (fun i => S i A) (T A)
  rep_act {A B x a} (hx : (row A).Rep x a) (e : A.Iso B) :
    (row B).Rep (fun i => (S i).act e (x i)) (T.act e a)
  rep_sum {A B x y a b} (hx : (row A).Rep x a) (hy : (row B).Rep y b) (h : A.Same B) :
    (row h.sum).Rep (fun i => (S i).sum h (x i) (y i)) (T.sum h a b)
  rep_mul {A B x y a b} (hx : (row A).Rep x a) (hy : (row B).Rep y b) :
    (row (A * B)).Rep (fun i => (S i).mul (x i) (y i)) (T.mul a b)

/-- Existence of limits. -/
class LimitTheory : Prop where
  exists_limit {ι : Type u} (u : Ultrafilter ι) {C : Ac.{u}} [Tensor C] [Rows C]
    (S : ι → LMS C) : ∃ T, Nonempty (Limit u S T)

end OAI.NumberTheory.Langlands.LMS
