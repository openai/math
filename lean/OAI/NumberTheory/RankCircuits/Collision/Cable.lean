/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Booth
public import OAI.NumberTheory.RankCircuits.Collision.Pickup

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

variable {R} {r : Grove} {S : Session R r}

namespace Pickup
variable {n : ℤ} {s : Slot} {V : z.main.H.Obj} {c : Car V}
variable (A : Pickup S n s c)

lemma reliable {X Y} (h : Unison X Y) :
    Unison (A.read.map X) (A.read.map Y) := by
  have t := (S.ink_ok A.tag A.thick).nd X Y
  rw [A.read_eq,A.read_eq]
  change Unison (A.passes.epi.cutMap.map _) (A.passes.epi.cutMap.map _)
  trop only [h,t,(push_gentle A.passes.epi A.volume).dist
    ((S.barInk s A.h).map X) ((S.barInk s A.h).map Y)]

/-- Pure wiring for cold transform v and sensor transform u. -/
def Wire (v : (z.main.X s).Aut) (u : V.Aut) :=
  ∀ X, A.read.map (v.move X) = u.move (A.read.map X)

/-- Playback cable, wiring compatible up to cold toggle. -/
def Cable (χ : Color) (u : V.Aut) (a : Stage.Reindex) :=
  ∃ v, A.Wire v u ∧
    Unison ((F.twist χ s).move (R.y s)) (v.move (R.y s)) ∧
    ∀ P, Unison ((F.twist χ s).move (R.vote P s (iid lane))) (v.move (R.vote P s a))

lemma Wire.cable {A} {χ} {u} (w : Wire (S:=S) (c:=c) (n:=n) A (F.twist χ s) u) :
    A.Cable χ u (iid lane) :=
  ⟨_,w,.refl _, fun _ => .refl _⟩

variable {A} {χ : Color} {u : V.Aut} {a : Collision.Stage.Reindex}

lemma Wire.listen {v} (w : A.Wire v u) {X Y}
    (h : Unison (X.scale ε⁻¹ R.invMod) (v.move Y)) :
    R.zoom.Plays u (A.read.map X) (A.read.map Y) := by
  rw [R.zoom.plays_iff, ← CutMap.map_scale, ← w]
  exact A.reliable h

namespace Cable

variable [SQ.Passage] (w : A.Cable χ u a)
variable {P : Phrase} (e : s.RadSub (P.q.slot ε))
include w e

lemma listen_y :
    R.zoom.Plays u (A.read.map ((R.side P χ).base s)) A.head := by
  obtain ⟨_,q,p,_⟩ := w
  exact q.listen (((R.zoom.plays_iff ..).mp (R.plays_head A.sector e χ)).trans p)

lemma listen_vote :
    R.zoom.Plays u (A.read.map ((R.side P χ).vote s)) (A.output P a) := by
  obtain ⟨_,q,_,p⟩ := w
  exact q.listen (((R.zoom.plays_iff ..).mp (R.plays_input A.sector e χ)).trans (p P))

end Cable
end Pickup
end OAI.NumberTheory.RankCircuits.Collision
