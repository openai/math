module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Month.Valid.Booking

/-!
# Annual sales
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {k : v.Pick}

variable {x y : Qty} {a b : v.Sky}

lemma clear.add (h : v.clear x a) (j : v.clear y b) : v.clear (x+y) (a+b) := by
  rw [clear,map_add,← Prod.mk_add_mk,map_add,Mount.Wide,map_add,map_add]
  refine ⟨fun c e => ?_, h.2.1.add_nonneg j.2.1.1,h.2.2.add j.2.2⟩
  rw [Pi.add_apply,h.1 c e,j.1 c e,add_zero]

lemma clear.widen (h : v.clear x a) (s : v.F.supports y) (le : x ≤ y) : v.clear y a :=
  ⟨s,h.wide fun _ => Rat.cast_le.mpr (le _)⟩

variable {D : Type} [AddCommGroup D] {p : v.Plan D} {d e : D}

lemma Plan.add (h : p.zone x d) (j : p.zone y e) : p.zone (x+y) (d+e) := by
  rw [p.clear,map_add]
  exact ((p.clear ..).mp h).add ((p.clear ..).mp j)

lemma Plan.widen (h : p.zone x d) (s : v.F.supports y) (le : x ≤ y) : p.zone y d :=
  (p.clear ..).mpr (((p.clear ..).mp h).widen s le)

namespace Month

lemma raises (m : Month P k) (h : p.zone x d) :
    (m.recipe p).duo.Raises x d :=
  fun _ _ j => Plan.add j h

namespace Valid
variable {m : Month P k} (h : m.Valid)
variable [Bakery.Kit] (g : v.m.Good) (l : v.m.HasLanes)
include h g l

lemma pays {b : v.Yaw} (z : v.m.zone y b) (c : Bool) :
    (P.office k).duo.Pays v.st y b ((P.office k).duo.cut b c) c := by
  rw [←h.duo]
  have p := (h.backed g l v.sight).pays z (m.raises z) c
  exact {
    raises := p.raises
    free := fun u d A i w => p.free u d A i (widen_ord w)
    blend := fun u d A B i j w w' f =>
      p.blend u d A B i j (widen_ord w) (widen_ord w') (widen_fits f) }

lemma sales : (P.office k).duo.Sales v.st v.head :=
  fun _ _ z => h.pays g l (g.zone z)

end Valid
end Month
end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
