module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxTent
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
public import OAI.NumberTheory.Langlands.LatticeModifications.Era.Eligible.BoxSeason
public import OAI.NumberTheory.Langlands.LatticeModifications.Tariff

/-!
# Throughput specification

At a station, assuming viewport price scale bounded below.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u}

def Viewport.Thick {U : UFrame I} (v : Viewport U) :=
  ∃ δ > 0, ∀ᶠ i in U.f, δ ≤ v.width i

/-- Admissible tolerance parameters, depending only on dimension. -/
structure Crystal.Tuning where
  list : ℕ → Set Crystal.Tolerance
  tunes (d) : Crystal.Tunes (list d)

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {U : UFrame I} {v : Viewport U} {r : Station I l y}

structure BoxOffice.License (O : BoxOffice C r v)
    (P : Reserve) (tent : BoxTent S) (T : Crystal.Tuning) : Prop where
  valid {A} : r.Valid U A → O.valid A
  upper {A} (h : r.Valid U A) {Z} (b : Stand r.v Z) :
    b.Good U r.v0.tariff →
    b.Staffed r A U →
    b.Upper r A v (O.surface A (valid h))
  sells {Z} {J : Type} (E : Era r.v Z J) {B n} {V : UFrame J} {ω} {z} :
    E.Shelter tent U r.v0.tariff B n V →
    E.Framed V ω →
    Tendsto E.R V.f atTop →
    z ∈ Crystal.wing E.cone →
    Nonempty (O.Fair E V ω z (T.list (Fintype.card (S.Pegboard Z))) (E.Eligible r U V B P))

end OAI.NumberTheory.Langlands.LatticeModifications
