module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Cleared.Song
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Dock.Exit
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Cleared.RimTwins

/-!
# Score of a marked return
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open Profile Mosaic Polygon AG
variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {p : ℕ} [Fact p.Prime]
  {R S : Type} [CommRing R] [CommRing S] [ZeroCast R p] [ZeroCast S p]
  {d : Dock p R} {e : Dock p S}
  {z : d.A} {x x' : P.VertexData d.A}

namespace Cleared
variable (h : Cleared a z x) (k : ℕ) (σ : Equiv.Perm E)

def Root (g : Gauge n E (d.Slip k)) : Prop :=
  d.flow k σ g * Gauge.map (d.token k).pay h.tally = g

variable {B C : Type} [CommRing B] [CommRing C]

def music (g : Gauge n E (d.Slip k)) (f : d.Slip k →+* B) : Stave P a B :=
  h.song (f.comp (d.token k).pay) (Gauge.map f (d.flow k σ g))

lemma map_music (g : Gauge n E (d.Slip k)) (f : d.Slip k →+* B) (m : B →+* C) :
    Stave.map m (h.music k σ g f) = h.music k σ g (m.comp f) :=
  h.map_song ..

section Change

variable (h' : Cleared a z x')
    (hz : z ∣ (p : d.A)^k)
    (hx : VertexData.map (d.token (k+k)).pay x = VertexData.map (d.token (k+k)).pay x')

include hz hx

lemma near_root (g : Gauge n E (d.Slip k)) :
    h.Root k σ g ↔ h'.Root k σ g := by
  rw [Root,Root,h.near_tally h' p k hz hx]

lemma near_music (g : Gauge n E (d.Slip k)) (f : d.Slip k →+* B) :
    h.music k σ g f = h'.music k σ g f := by
  refine Stave.ext ?_ (funext fun b => ?_)
  · simp only [music, song, vertex_comp, h.near_data h' p k hz hx]
  · simp only [music, song, forehead, send_comp, h.near_rim h' p k hz hx]

end Change

section Along
variable {y : e.A} {v : P.VertexData e.A} (h' : Cleared a y v)
  (m : R →+* S) (hm : e.r ∣ m d.r)
  (hz : d.along e m hm z = y)
  (hx : VertexData.map (d.along e m hm) x = v)
local notation "down" => trim p k (d.along e m hm)
include hz hx

lemma move_root {g : Gauge n E (d.Slip k)} (r : h.Root k σ g) :
    h'.Root k σ (Gauge.map down g) := by
  have c : (down).comp (d.token k).pay = (e.token k).pay.comp (d.along e m hm) :=
    RingHom.ext fun _ => trim_pay ..
  have e := congrArg (Gauge.map down) r
  rw [map_mul, Dock.along_flow, ← Gauge.map_comp_apply, c, Gauge.map_comp_apply,
    h.move_tally _ h' hz hx] at e
  exact e

lemma move_music (g : Gauge n E (d.Slip k)) (f : e.Slip k →+* B) :
    h.music k σ g (f.comp down) = h'.music k σ (Gauge.map down g) f := by
  have c : (f.comp down).comp (d.token k).pay = (f.comp (e.token k).pay).comp (d.along e m hm) :=
    RingHom.ext fun _ => congrArg f (trim_pay ..)
  rw [music, music, Gauge.map_comp_apply, c, Dock.along_flow, h.move_song _ h' hz hx]

end Along

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Cleared
