module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeLow
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.WideFilm

/-!
# Costumes constant over the film (including across widths)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticShtukas

open Supply Emission Rush
open Galley

variable {K : Ac.{0}} [Tensor K] {S : Script} {X : Type}

abbrev Emission.Variable.Layout (v : Variable K S X) :=
  Galley.Layout v.ref.bench.S

abbrev Emission.Variable.dress (v : Variable K S X) (A : v.Layout) :
    Variable K S X :=
  ⟨v.ref.resize A, v.lamp, v.buttons⟩

variable {E : Type} [Field E] [NumberField E] {g : FieldSetup E}
variable {p : Nat.Primes} {l : g.Scope p}

abbrev Rush.WideFilm.dress (q : WideFilm l K S) (A : q.reel.Layout) :
    WideFilm l K S :=
  ⟨q.reel.dress A, q.ask⟩

end OAI.NumberTheory.Langlands.LatticeModifications
