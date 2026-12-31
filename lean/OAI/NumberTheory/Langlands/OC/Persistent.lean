module

public import OAI.NumberTheory.Langlands.OCRealization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Limit

/-!
# Persistence for ordinary coordinates (interface)

Data existence statements needed for Paper 1 `exist:prescribed`;
also exhaustion form of `amb:persistence` for ordinary coordinates.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


open ArithmeticIntersections

/-- Composite scale; used for arithmetic ultralimits. -/
def Scale.sigma {I : Type} (U : UFrame I) (s : I → Scale) : Scale where
  ι := Σ i, (s i).ι
  U := (U.bind fun i ↦ ⟨(s i).U⟩).ultra
  D x := (s x.1).D x.2
  D_pos x := (s x.1).D_pos x.2
  grows := by
    apply tendsto_atTop.2
    intro b
    change ∀ᶠ i in U.f, ∀ᶠ j in (s i).U, b ≤ (s i).D j
    exact .of_forall fun i ↦ tendsto_atTop.1 (s i).grows b
  dvd m hm := by
    change ∀ᶠ i in U.f, ∀ᶠ j in (s i).U, m ∣ (s i).D j
    exact .of_forall fun i ↦ (s i).dvd m hm

class Persistent : Prop where
  /-- Limit of data over single fields. -/
  ultra {I : Type} {U : UFrame I} [U.CI] {R : I → Arith} {S : Arith}
      (p : Arith.Passage U R S) (s : I → Scale) (F : I → LField)
      (cofinal : ∀ E, ∀ᶠ i in U.f, E ≤ F i)
      (good : ∀ i, ∃ d : Data (s i) (R i), d.Good (F i)) :
    ∃ d : Data (Scale.sigma U s) S, d.Full
  /-- Restrict supply along ultrafilter pushforward. -/
  reindex {s t : Scale} {R : Arith} (e : s.ι → t.ι)
      (hU : Tendsto e s.U t.U) (hD : ∀ᶠ i in s.U, t.D (e i) = s.D i)
      {d : Data s R} (hd : d.Full) :
    ∃ d' : Data t R, d'.Full
  /-- Strong map. -/
  push {s : Scale} {R S : Arith} (m : Arith.Map R S) (hm : m.Strong)
      {d : Data s R} (hd : d.Full) :
    ∃ d' : Data s S, d'.Full

end OAI.NumberTheory.Langlands.OC
