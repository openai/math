module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Fridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Meal.Savor
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Boiler
public import OAI.NumberTheory.Langlands.LatticeModifications.Census

/-!
Abstract transport demand: for fixed Crown, scheduled savory rigs induce heat claims.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}

open Link
attribute [local instance_reducible] Roster.duo

variable {L : Patch l}

variable [GenericKit.{0}] {N : LabelKit} {R : RateAtlas N} [Serre.Available.{0}]
open Filter

def Icicle (f : Fleet R p) {h : L.Fit} {s : Spark l} {m : ℕ}
    (k : Crown (s.diadem h m)) : Prop :=
  ∀ {fan : Fan h.shape} {w : fan.Wrap} {O : Layer h.shape}
    {hh : (1 : ℕ∞) ≤ O.level} {I : Type} {b : I → Wall.Badge h.shape (l.roster Unit).home}
    {K : Type} [Fintype K] [Fintype I]
    (M : Meal w hh b K) (d : fan.Dial)
    {a depth D r : ℝ},
    M.Prepared s r → a ∈ Set.Ioo (0 : ℝ) 1 → s.v ≤ depth →
    0 < D → D < 1 - (1-a) → Patch.Boiler.{0} h (1-a) D D →
    (∀ᶠ X in atTop, M.Savor d D X (k.crop X)) → M.Heats f s d a depth D

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle
