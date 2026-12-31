module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Rider

/-!
# Marks of a valid recipe
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

variable {I σ : Type} {M : Machine I} {s : Station I} {p : Lamps M}
    {H : Type} [AddCommGroup H] {O : Orchard σ}
    {D ι : Type} [AddCommGroup D]

namespace Recipe

open Filter
variable {q : Annual s p O H} {r : Recipe q D} {h : Heading D ι}

variable {x : Qty} {a b : D} {A : I → Tokens} {m : I → Marker}

lemma due_add (r : Recipe q D) (a b k) :
    r.due (a+b) k = r.due a k + r.fee b := by
  cases k
  · exact map_add ..
  · change addC _ _ = addC _ _ + _
    rw [map_add]
    exact funext fun _ => add_right_comm ..

namespace Valid

variable (g : r.Valid h)
include g

lemma due (v : q.Ready) (z : r.zone x a) (k) :
    O.Valid (r.due a k) := by
  cases k
  · exact g.valid z
  · exact (g.valid z).shift v.sound v.window.le

lemma current (z : r.zone x a) (h : Mark s x A m) :
    q.VQual (r.aperture a) A :=
  g.wide z _ (Station.variety_near h.width)

lemma post (z : r.zone x a) (h : OrdMark s x A m) :
    q.Post (r.aperture a) A m :=
  ⟨g.current z h.toMark, x, h⟩

lemma fee_live (z : h.live x a) (w : Mark s x A m) :
    O.Live (q.z (r.aperture a) A) (r.fee a) :=
  (g.live z).2 _ (Station.variety_near w.width)

end Valid

end Recipe

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
