module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Manifest

/-! Tickwise evaluation of tours -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]


namespace Tour
variable {X : Type} {E : X → X → Type} {x y : X} {C : Type} [Category.{0} C]
variable [Limits.HasZeroMorphisms C]

open Classical in
def fee (s : Tour E x y) (m : Model E C) : m.obj x ⟶ m.obj y :=
  if h : s.Valid m then (s.eval m h).hom else 0

omit [Serre.Available.{0}] in
theorem fee_eq (s : Tour E x y) (m : Model E C) (h : s.Valid m) :
    s.fee m = (s.eval m h).hom := dite_eq_left h

end Tour

namespace Tube
variable (a : Tube l H M)

def tickArrow (t : T) : Tour.Model (Arrow (T := T) (M := M)) (bowl a.U a.lamps).C where
  obj p := meal a.U a.lamps (p t)
  edge f := mealMap a.U a.lamps (f t)

variable {X : Type} {E : X → X → Type} {x y : X}
variable (s : Tour E x y) (f : Transport T M E)

abbrev eachTick (t : T) := f.comp (a.tickArrow t)

abbrev Warm :=
  s.All fun e => ∀ᶠ t in l, (mealMap a.U a.lamps (f.edge e t)).IsIso

theorem warm_valid (h : a.Warm s f) : s.Valid (a.trip f) :=
  h.mono fun _ k => a.send_iso _ k

theorem each_valid (h : a.Warm s f) : ∀ᶠ t in l, s.Valid (a.eachTick f t) :=
  (s.all_eventually l (fun t {_ _} e => IsIso ((a.eachTick f t).edge e))).mp <|
    h.mono fun _ k => k.mono fun _ u => ⟨u⟩

theorem track_fee (h : a.Warm s f) :
    Track (s.eval (a.trip f) (a.warm_valid s f h)).hom
      (fun t => a.via.map (s.fee (a.eachTick f t))) := by
  induction s with
  | atom e =>
    apply (a.track_send (f.edge e)).congr
    filter_upwards [a.each_valid _ _ h] with t k
    rw [Tour.fee_eq _ _ k]
    rfl
  | symm s ih =>
    apply (ih h).inv
    filter_upwards [a.each_valid _ _ h] with t k
    rw [Tour.fee_eq _ _ k, Tour.fee_eq s _ k]
    let z := s.eval (a.eachTick f t) k
    change a.via.map z.hom ≫ₐ a.via.map z.inv = aid _
    have e : z.hom ≫ₐ z.inv = aid _ := z.hom_inv_id
    rw [← AF.map_seq, e, AF.map_aid]
  | trans _ _ ih jh =>
    apply ((ih h.1).comp (jh h.2)).congr
    filter_upwards [a.each_valid _ _ h] with t k
    rw [Tour.fee_eq _ _ k, Tour.fee_eq _ _ k.1, Tour.fee_eq _ _ k.2]
    exact (a.via.map_seq ..).symm

