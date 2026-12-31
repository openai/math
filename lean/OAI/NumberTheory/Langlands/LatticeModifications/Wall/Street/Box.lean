module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Decode
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Seats
import OAI.NumberTheory.Langlands.LatticeModifications.TagsColumns

/-!
# Music layout for integral seeds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open Profile Mosaic Polygon
variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B V : Type} [CommRing A] [CommRing B] [CommRing V] [Algebra A V]
  {z : A} {π : A →+* B} {t : Vˣ}

def box (x : P.VertexData A) (t : Vˣ) (g : P.Vertex → Gauge n E V) : P.BoxView A V :=
  (quay A g,
   fun i => Columns.span A ((VertexData.map (algebraMap A V) x).move (fun _ => t) (.inr i) ()))

namespace Cleared
variable {x : P.VertexData A} {g : P.Vertex → Gauge n E V} {s : Gauge n E A}
    (h : Cleared a z x) (H : Leg z π) (inj : Function.Injective (algebraMap A V))
    (et : algebraMap A V z = t)
    (r : Route t x.input g) (hs : Gauge.map (algebraMap A V) s = g 0)

include h H inj et r hs

lemma seats : ∃ u : P.Cast a B, Layout inj π (Inverts.of_unit et) (box x t g) u := by
  apply Street.seats H _ _ (r.follows H inj et)
  · exact (r.returns_iff H inj et a).mpr (h.erased _ ((H.kernel z).mpr dvd_rfl))
  · funext e
    change Columns.span A (g 0 e) = _
    rw [←hs]
    have hh := Columns.span_mul_map (1 : Mat n V) (s e)
    rw [one_mul] at hh; exact hh
  · intro i
    let j : P.Panel := .inr i
    have m : (P.step j).Modifies t (Coset.mk A 1)
        (Coset.mk A ((VertexData.map (algebraMap A V) x).move (fun _ => t) j)) := by
      have h0 := Coset.mk_mul_map (R := V) 1 (x.before j)
      rw [one_mul] at h0
      exact ⟨_, h0, rfl⟩
    exact m.down inj H et.symm rfl

lemma seats_decode {u : P.Cast a B}
    (L : Layout inj π (Inverts.of_unit et) (box x t g) u) :
    Decode (h.song π (Gauge.map π s)) u where
  leaf b v := seats_layer H inj (h.leaf H inj et r hs b v) ((u.1 b).project v)
    (congrFun (L.block.block b) v)
  tail i := seats_layer H inj (h.tail H inj et i _) (u.2 i) (L.aux i)

lemma decode_seats {u : P.Cast a B}
    (D : Decode (h.song π (Gauge.map π s)) u) :
    Layout inj π (Inverts.of_unit et) (box x t g) u := by
  obtain ⟨u', L⟩ := h.seats H inj et r hs
  exact (h.seats_decode H inj et r hs L).unique D ▸ L

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Cleared
