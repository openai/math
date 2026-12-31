module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Threshold
import OAI.NumberTheory.Langlands.LatticeModifications.EmissionCanopy

/-!
Entry arrows are natural along walks in the larger sector.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Emission
open Supply Travel _root_.CategoryTheory Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {β : TempoBand U} {γ : TempoBand V}
  {A : S.Patch} {B : T.Patch} {c g F : Face} {i j : S.Pad U}

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {D : Depot K}
  {x : Years K S} {y : Years K T}
  {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}

namespace Depot.Threshold

def Square (D : Depot K) (x : Years K S) (A : S.Patch) (c g F : Face) (i j : S.Pad U) : Prop :=
  D.walk x A c F i j ≫ D.enter U x c g j.data =
    D.enter U x c g i.data ≫ D.walk x A g F i j

variable [Theme.GrowLaw] (h : D.Threshold x β p s A c g F) (l : D.BasicLaw)
include h l

private lemma tile {m} (t : A.Tile β g F i j m) : Square D x A c g F i j := by
  classical
  have v := h.large.step l t
  have u := h.small.step l (h.small.reuse (fits_narrow h.le t.src)
    (fits_narrow h.le t.tgt) t t.inc₁.tgt.works)
  have := v.iso
  have z := h.gate t.inc₁.tgt
  unfold Square
  rw [← cancel_mono (D.incl U x g j.data m), Category.assoc,
    ← l.base.comm (h.gate t.inc₂.src) z u.right v.right,
    ← Category.assoc, u.eq, Category.assoc _ _ (D.incl U x g _ m), v.eq,
    l.base.comm (h.gate t.inc₁.src) z u.left v.left]

private lemma two {z} (hi : A.Fits β g F i) (hj : A.Fits β g F j)
    (hz : A.Fits β g F z) (a : i.tempo ≤ j.tempo) (b : j.tempo ≤ z.tempo)
    (s₁ : Square D x A c g F i j) (s₂ : Square D x A c g F j z) :
    Square D x A c g F i z := by
  unfold Square at *
  rw [← (h.small.tracks l).comp_assoc (fits_narrow h.le hi) (fits_narrow h.le hj)
      (fits_narrow h.le hz) a b, s₂, ← Category.assoc, s₁, Category.assoc,
    (h.large.tracks l).comp hi hj hz a b]

private lemma tail {z} (hi : A.Fits β g F i) (hj : A.Fits β g F j)
    (hz : A.Fits β g F z) (a : i.tempo ≤ j.tempo) (e : z.tempo = j.tempo)
    (s₁ : Square D x A c g F i z) (s₂ : Square D x A c g F j z) :
    Square D x A c g F i j := by
  have := (h.large.tracks l).iso hj hz e.symm
  unfold Square at *
  rw [← cancel_mono (D.walk x A g F j z), Category.assoc, ← s₂,
    (h.small.tracks l).comp_assoc (fits_narrow h.le hi) (fits_narrow h.le hj)
      (fits_narrow h.le hz) a e.ge, s₁, Category.assoc, (h.large.tracks l).comp hi hj hz a e.ge]

lemma walk (hi : A.Fits β g F i) (hj : A.Fits β g F j) (a : i.tempo ≤ j.tempo) :
    D.walk x A c F i j ≫ D.enter U x c g j.data =
      D.enter U x c g i.data ≫ D.walk x A g F i j := by
  obtain ⟨k, z, _, _, ez, _, ⟨_, t⟩, ⟨_, u⟩, _, v⟩ := h.large.canopy hi hj a
  exact h.tail l hi hj u.tgt a ez
    (h.two l hi t.tgt u.tgt t.step.1 u.step.1 (h.tile l t) (h.tile l u)) (h.tile l v)

end Depot.Threshold
end Emission
end OAI.NumberTheory.Langlands.LatticeModifications
