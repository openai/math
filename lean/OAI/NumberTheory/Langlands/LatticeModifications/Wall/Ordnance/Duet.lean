module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Offer

/-!
# Duets

Comparisons of two measurement scripts on a common book. Legs specify
call and width matching.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


namespace Ordnance
open AG Lab

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type}


inductive Interval
  | equal
  | scale (q : ℚ)
  | wall

def Interval.hears (m : Interval) (P : Desk) (s t : P.Script) :=
  match m with
  | .equal => P.Agree s t
  | .scale q => P.Blend s t (↑(q-1)) t
  | .wall => P.Cong s t

variable [Finite σ] [Finite τ] [Finite ρ]

def Duet (b : B.ChartBook ρ)
    (f : Chord A σ B ρ) (g : Chord B τ B ρ) (m : Interval)
    (x : A.Leaf σ) (y : B.Leaf τ) :=
  ∃ (z : B.Rig) (h : b.shelf.Active z)
    (i : x.val.Leg (b.quote z h) f.call f.width)
    (j : y.val.Leg (b.quote z h) g.call g.width),
    f.Reserved x.book (b.booking z) i.map ∧
    g.Reserved y.book (b.booking z) j.map ∧
    m.hears _ (i.hom.script x.script) (j.hom.script y.script)

/-- Same geometry with specified labels; used to share label systems in
lemma statements. -/
abbrev usingLabels (A : Ordnance S) (D : Setting R) : Ordnance S := { A with D }

/-- After common refinement, compare sectorwise. Labels must be the
same on both sides. -/
def Duets (A : Ordnance S) {B : Ordnance T} (b : B.ChartBook ρ)
    (f : Chord (A.usingLabels B.D) σ B ρ) (g : Chord B τ B ρ)
    (m : Interval) (u : (A.usingLabels B.D).Offer σ) (v : B.Offer τ) :=
  ∃ s : ℤ, AfterFine B.D fun V c =>
    u.CanTest V c ∧ v.CanTest V c ∧
    ∀ δ, Duet b f g m (u.test δ c) (v.test (δ+s) c)

end Ordnance

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
