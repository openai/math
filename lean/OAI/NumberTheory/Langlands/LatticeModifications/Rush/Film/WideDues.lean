module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Dues
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Growth
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Connect

/-!
# Terminal dues at altered layouts

Redex for matching billed wages when a plan ends in
the native layout (possibly only propositionally).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission


variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {S : Script}
  (q : Film l K S)

variable [Serre.Available.{0}] (D : Depot K)
  {R : Theme I} {x : Years K R} {V : UFrame J} {b : U.Branch (stage V)}

abbrev resizedTerm (c F : Face) (t : Terrain l y) (w : ℝ)
    (n : (q.years (fun _ : Index => w)).Layouts) : Lab.Venue (orth c) :=
  D.hub ((q.years fun _ => w).resize n) c (q.pad F t)

def wideDues (c F : Face) (T : J → Terrain l y) (W : J → ℝ)
    (k : Shift x b (q.finalYears W)) (i : R.Pad U)
    (f : ∀ j n, (q.resizedTerm D c F (T j) (W j) n).C.Obj → ℂ)
    (m : x.Layouts) (n : (q.finalYears W).Layouts) :
    (D.hub (x.resize m) c i).C.Obj → ℂ :=
  Lab.Venue.bill V _ (D.sendOff (k.resize m n) (q.finalPatch T)
    (W := V) (Z := fun _ => frame) (.id _) c F i (q.finalPad V F T))
    (fun j => f j (fun i => n ⟨j,i⟩))


theorem wideDues_eq (c F : Face) (T : J → Terrain l y) (W : J → ℝ)
    (k : Shift x b (q.finalYears W)) (i : R.Pad U)
    (f : ∀ j n, (q.resizedTerm D c F (T j) (W j) n).C.Obj → ℂ)
    (n) (e : n = (q.finalYears W).asWorn) :
    q.wideDues D c F T W k i f x.asWorn n =
      q.dues D c F T W k i (fun j => f j (q.years (fun _ => W j)).asWorn) :=
  e ▸ rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
