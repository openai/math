module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Threshold
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Tracks

/-!
# Walk to larger face, then enter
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

omit [Serre.Available] in
lemma Years.Ground.age_pad (h : x.Ground β p s A g F) (hi : A.Fits β g F i) :
    x.Age U p s {i.card} g i.data :=
  (h.era.dawn hi.pal).age (h.era.under hi.toLayout) hi.works h.ne
    (fun _ b => hi.pal.1.trans (hi.active.covers _ b))

namespace Depot.Threshold

abbrev entry (D : Depot K) (x : Years K S) (A : S.Patch)
    (c g F : Face) (i j : S.Pad U) : (D.hub x c i).C ⟶ (D.hub x g j).C :=
  D.walk x A c F i j ≫ D.enter U x c g j.data

variable (h : D.Threshold x β p s A c g F)
include h

lemma iso (d : D.Plus) (hi : A.Fits β g F i) : IsIso (D.enter U x c g i.data) :=
  d.enter_iso (h.gate_fits hi) (h.small.age_pad (fits_narrow h.le hi)) (h.large.age_pad hi)

variable [Theme.GrowLaw] (l : D.BasicLaw)
include l

lemma entry_iso (d : D.Plus) (hi : A.Fits β c F i) (hj : A.Fits β g F j)
    (e : i.tempo = j.tempo) : IsIso (entry D x A c g F i j) := by
  have := h.iso d hj
  have := (h.small.tracks l).iso hi (fits_narrow h.le hj) e
  unfold entry
  infer_instance

lemma entry_passport (hi : A.Fits β c F i) (hj : A.Fits β g F j) (e : i.tempo ≤ j.tempo) :
    (D.hub x c i).Passport (D.hub x g j) (c.route g) 1 (entry D x A c g F i j) := by
  have := (h.small.passport l hi (fits_narrow h.le hj) e).comp
    (l.base.enter (h.gate_fits hj))
  rw [one_mul] at this
  exact this

end Depot.Threshold

end Emission

end OAI.NumberTheory.Langlands.LatticeModifications
