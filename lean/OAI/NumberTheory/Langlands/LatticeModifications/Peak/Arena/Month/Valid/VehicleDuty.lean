module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Sales
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Anchor

/-!
# Protection on duty

Cut plates of a valid month in a pricing zone satisfy the layer
squeeze condition. A station allowed to use this for protection
therefore gives a ward.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall

namespace Arena.Month.Valid
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {k : v.Pick}
variable {m : Month P k} (h : m.Valid) (g : v.m.Good) (l : v.m.HasLanes) {x : Qty}

include h g l

lemma duty {D} [AddCommGroup D] (p : v.Plan D) {b : D}
    (z : p.zone x b) (c) :
    ∃ j d, m.q.active j ∧ m.O.Valid d ∧
      (m.recipe p).duo.cut b c = m.q.plate j d := by
  refine ⟨(m.recipe p).aperture b, (m.recipe p).due b c,
    (h.active _).mpr ((p.clear _ _).mp z).pos, ?_, rfl⟩
  have vld := (h.recipe p l g).valid z
  cases c
  · exact vld
  · exact vld.shift h.ready.sound h.ready.window.le

lemma slotDuty {b} (z : (P.office k).duo.zone x b) (c) :
    ∃ j d, m.q.active j ∧ m.O.Valid d ∧
      (P.office k).duo.cut b c = m.q.plate j d := by
  rw [← h.duo]
  exact h.duty g l v.sight z c

lemma standsWard [Bakery.Kit] {K}
    (a : Anchor v.st (P.lamp k) K)
    (f : ∀ j d, m.q.active j → m.O.Valid d →
      ∀ x, Protected v.st K x (m.q.plate j d) ∧
        ∀ y, Tight v.st x y (m.q.plate j d) (m.q.plate j d)) :
    Ward v.st (P.office k).duo v.head K where
  toAnchor := a
  rates := h.rates g l
  protect {x b} z c := by
    obtain ⟨j,d,i,w,e⟩ := h.slotDuty g l z c
    rw [e]
    exact (f j d i w x).1
  holds x b z _ white le := by
    refine ⟨Plan.widen (p:=v.sight) z white.supports le, fun c => ?_⟩
    obtain ⟨j,d,i,w,e⟩ := h.slotDuty g l z c
    rw [e]
    exact (f j d i w x).2 _

end Arena.Month.Valid
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
