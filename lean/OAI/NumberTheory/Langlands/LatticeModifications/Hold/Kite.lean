module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Dart
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Drain

/-!
Change of tapes into whole-word coordinates.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT
namespace Hold

variable {I : Type} {M : Machine I} {U : UFrame I}
variable {a b c : Batch M.N}

open Cuisine
open scoped Ac

section
variable [Serre.Available.{0}] {p : Lamps M}

private lemma Undo.id {f : Tape M a b} {g : Tape M b a} (s : Undo U f g)
    (h : (plank U p).ok (glow p b)) :
    mealMap U p f ≫ₐ mealMap U p g = aid _ := by
  rw [meal_seq h, meal_same s, meal_id]

lemma Seam.iso {f : Tape M a b} (s : Seam U f)
    (ha : (plank U p).ok (glow p a)) (hb : (plank U p).ok (glow p b)) :
    (mealMap U p f).IsIso := by
  obtain ⟨_, _, u, v⟩ := s.back
  exact ⟨_, u.id hb, v.id ha⟩

end

def kite (a b c d : Batch M.N) : Tape M ((a.mul b).mul c) (b.mul d) :=
  ((Rib.braid a b).band.wr c).seq <|
    (Rib.assoc b a c).band.seq ((dart (a.mul c) d).wl b)

variable {d b' : Batch M.N}

lemma kite_seam (s : Seam U (dart (a.mul c) d)) : Seam U (kite a b c d) :=
  ((Seam.band _).wr _).seq ((Seam.band _).seq (s.wl _))

lemma kite_nat (s : Seam U (dart (a.mul c) d)) (f : Tape M b b') :
    (((f.wl a).wr c).seq (kite a b' c d)).Same U ((kite a b c d).seq (f.wr d)) := by
  unfold kite
  rw [← Tape.assoc, ← Tape.wr_seq, ← Rib.band_braid_right, Tape.wr_seq, Tape.assoc]
  rw [Tape.assoc]
  refine (Tape.Same.refl _).seq ?_
  rw [← Tape.assoc, ← Rib.band_assoc_left, Tape.assoc, Tape.assoc]
  exact (Tape.Same.refl _).seq (s.right f).symm

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
