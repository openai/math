module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Fringe
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Ground.Story
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Delivery

/-!
# Transport through a visibility recut
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Lab Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {c : Seal.Mode}


namespace Glimpse

variable [Price.InitialAPI] [BookLaw] [SealLaw] [DayLaw] [Theme.GrowLaw]
variable (h : Glimpse F G) (l : (bareDepot K c).Law) (t : Tells K c)
include h l t

variable {A : S.Patch} {B : T.Patch} {β : TempoBand U} {H : Face}
    {i : S.Pad U}

lemma walk {j} (ne : F.Nonempty) (g : x.Ground β p s A G H)
    (hi : A.Fits β G H i) (hj : A.Fits β G H j) (le : i.tempo ≤ j.tempo) :
    (x.fringe U c F G i.data).Move (x.fringe U c F G j.data) c (F.route G) 1 1
      ((bareDepot K c).walk x A F H i j) ((bareDepot K c).walk x A G H i j) := by
  refine g.story l.toBasicLaw ne h.le
    (fun m n => (x.fringe U c F G m).Move (x.fringe U c F G n) c (F.route G) 1 1)
    (fun a b => h.incl l t a b) ?_ ?_ hi hj le
  · intro _ _ _ _ _ _ _ a b
    simpa only [one_mul] using a.comp b
  · intro _ _ _ _ a _ _
    simpa only [inv_one] using a.backward

theorem dispatch [CableKit] {j r r'}
    (ne : F.Nonempty)
    (d : k.Delivers p q s B F H i j r)
    (d' : k.Delivers p q s B G H i j r') :
    (x.fringe U c F G i.data).Move (y.fringe V c F G j.data) c (F.route G) r r'
      ((bareDepot K c).dispatch k B F H i j) ((bareDepot K c).dispatch k B G H i j) := by
  obtain ⟨_, w⟩ := d'.wall
  have a := d'.board
  have e := h.emit l t (d.air a) (d'.air a)
  have v := h.walk l t ne w.ground (d'.fits a w) w.fits w.le
  rw [d.eq l a,d'.eq l a]
  simpa only [mul_one] using e.comp v

end Glimpse
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
