module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Round
public import OAI.NumberTheory.Langlands.LatticeModifications.Quake
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Dial

/-!
# The finite reading horizon

Divide a period into slabs recording the states used by the faithful representation.
One summand reads all legs, while other summands read single auxiliary panels.
We define horizon indices already for a profile alone; varying the dial moves
the slab cuts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Profile

variable {n : ℕ} {E : Type} (P : Profile n E)

abbrev pairs : Option P.Aux → ℕ
  | none => P.word.length
  | some _ => 1

abbrev Horizon (b : Option P.Aux) := FieldSetup.Round.Segment (P.pairs b)

/-- Standard and dual vertices read on a slab (main summand). -/
def reading : P.Horizon none → P.Vertex × P.Vertex
  | .inl (i,true) => if (P.word.get i).down then (i.castSucc,i.succ)
    else (i.succ,i.castSucc)
  | .inl (i,false) => (i.succ,i.succ)
  | .inr _ => (0,0)

/-- At an auxiliary summand, whether reading the panel rather than resting. -/
def active (i : P.Aux) : P.Horizon (some i) → Bool
  | .inl (_,d) => d
  | .inr _ => false

end Profile

namespace FieldSetup.QuakeShape

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} (a : S.QuakeShape) (p : Nat.Primes) (s : Bool)

abbrev Horizon := (a.profile s).Horizon
abbrev pairs := (a.profile s).pairs


def panel : (b : Option S.clock.Aux) → Fin (a.pairs s b) → S.clock.Panel
  | none, i => .inl ((a.arr s).legEquiv i)
  | some j, _ => .inr j

def jumpLo (b) (i : Fin (a.pairs s b)) : S.clock.Jump :=
  S.clock.onset (a.panel s b i)

def jumpHi (b) (i : Fin (a.pairs s b)) : S.clock.Jump :=
  ⟨(a.jumpLo s b i).1,(a.jumpLo s b i).2.rev⟩

def round (t : S.clock.Color) (b) : Round (a.pairs s b) :=
  Round.ofPairs p (fun i => t (a.jumpLo s b i)) (fun i => t (a.jumpHi s b i))

/-- Frequency slab, with start, stop, length, mass and hitting criterion. -/
abbrev slab (t : S.clock.Color) {b} : a.Horizon s b → Slab :=
  (a.round p s t b).slab p

lemma round_main (d : S.Dial) :
    a.round p s d.color none =
      Round.ofPairs p (fun i => d.t₁ ((a.arr s).legEquiv i))
        (fun i => d.t₃ ((a.arr s).legEquiv i)) := rfl

lemma round_aux (d : S.Dial) (j) :
    a.round p s d.color (some j) =
      Round.ofPairs p (fun _ => d.a₁ j) (fun _ => d.a₂ j) := rfl

end FieldSetup.QuakeShape
end OAI.NumberTheory.Langlands.LatticeModifications
