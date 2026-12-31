module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drum
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Staves

/-!
# Thread presentation of a tape with extras
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drum


variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type*}

variable (d : Drum S I) (r : Station I l y) (P : Reserve) (A : Badges) (t : d.Tape A) (i : I)

abbrev thread := Fin t.length ⊕ r.threads P A i

/-- For speed comparisons, each extra runs at the fast chip and speed. -/
def runs : d.thread r P A t i → Badge
  | .inl _ => d.fast
  | .inr u => u.1

abbrev atMicro (u) := r.micro i (d.runs r P A t i u)

abbrev atChip (u) := r.x (d.runs r P A t i u)

def pick : (u : d.thread r P A t i) → (d.atMicro r P A t i u).Leaf
  | .inl _ => d.leaf r i
  | .inr u => u.2.1

abbrev pitch (u) :=
  (d.atMicro r P A t i u).fee ((r.s i).score (d.runs r P A t i u)) (d.pick r P A t i u)

def route (X : r.poses A i) :
    (u : d.thread r P A t i) →
      S.chassis.Songs p (d.atMicro r P A t i u) (d.pick r P A t i u)
  | .inl j => d.note r i X (t.get j)
  | .inr u => r.route P A i X u

lemma pitch_inl (j) : d.pitch r P A t i (.inl j) = 0 := rfl

lemma pitch_inr (u) : d.pitch r P A t i (.inr u) = r.pitch P A i u := rfl

variable {K : LabelKit}

def staves (R : RateAtlas K) :
    Lab.Parts (d.lab r R P A t i) (fun u =>
      S.chassis.leafLab R (d.atChip r P A t i u)
        (d.atMicro r P A t i u) (d.pick r P A t i u)) :=
  ((r.staves R P A i).pile (d.stamp r R i) t.length).rename (by rintro (j|u) <;> rfl)

variable [GenericKit.{0}] {R : RateAtlas K}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

lemma cut_eq (D : Vox R p C) (X : r.poses A i) :
    d.cut r D P A t i X =
    D.weave.weave (d.staves r P A t i R)
      (fun u => D.leaf (d.atChip r P A t i u)
        (d.route r P A t i X u) (d.pitch r P A t i u)) := by
  rw [cut, r.cut_eq]
  symm
  refine (D.weave.weave_rename _ _ (fun
    | .inl j => D.leaf (d.chip r) (d.note r i X (t.get j)) 0
    | .inr u => D.leaf (r.x u.1) (r.route P A i X u) (r.pitch P A i u)) _ ?_).trans ?_
  · rintro (j|u) <;> rfl
  · exact D.weave.weave_pile _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Drum
