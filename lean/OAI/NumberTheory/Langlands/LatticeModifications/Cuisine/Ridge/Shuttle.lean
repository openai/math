module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Rule
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Sample
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage

/-!
# Aligned test flights under sampling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter Tide Emission
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I} {m : S.Records} {n : ℕ}
variable {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
variable (π : (W.bind V).Reindex U)

abbrev rowFlight (φ : Flight (x.machine m) n) (j : J) :
    Flight (rowMachine π x m j) n where
  q k := let v := φ.q (slice π j k); ⟨v.ped,v.gain,v.act⟩
  Y i k := φ.Y i (slice π j k)
  f i := fun k => (φ.f i).val (slice π j k)

variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]

abbrev Tickets (x : Years K S) (F : Face) (m : S.Records) (r : Recipe U (x.lamp m) Z)
    (wide : Qty → Prop) : Permit (x.machine m) :=
  fun w _ φ => φ.Valid (m.station U F) w ∧
    ∀ d, (r.wage wide).License (m.station U F) (x.viewer m) w 0 φ d

def Shuttles (x : Years K S) (F : Face) (m : S.Records) (r : Recipe U (x.lamp m) Z)
    (r' : ∀ j, Recipe (V j) (rowLamp π x m j) Z)
    (wide pitch : Qty → Prop) :=
  ∀ w, pitch w → ∀ A, RoleSpare U A →
    ∃ n, ∃ φ : Flight (x.machine m) n, Tickets x F m r wide w φ ∧
      Soon (m.station U F) φ ∧ apartFrom (m.station U F) A φ.all ∧
      ∀ᶠ j in W.f, Tickets (rowYears π x j) F (rowRecords π m j) (r' j) wide w (rowFlight π φ j)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
