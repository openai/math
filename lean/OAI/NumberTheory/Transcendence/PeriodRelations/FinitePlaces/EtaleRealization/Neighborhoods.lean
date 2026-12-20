module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Test.Basic
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
public import OAI.NumberTheory.Transcendence.Lefschetz.CoeffB
public import Mathlib.NumberTheory.Padics.RingHoms


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
variable {R k : Type} [CommRing R] [Field k] {p : ℕ}

/-- Embedding of the valuation ring; p cuts out the closed point. -/
structure IsVal (p : ℕ) (j : R →+* k) : Prop where
  closed : IsAlgClosed k
  inj : Function.Injective j
  val (x : k) : x ∈ Set.range j ∨ x⁻¹ ∈ Set.range j
  nonunit : ¬ IsUnit (p : R)
  radical (x : R) : ¬ IsUnit x → ∃ m : ℕ, (p : R) ∣ x ^ m

variable (j : R →+* k) (s : k →+* ℂ) (U : Test R p) (i : ℤ)

abbrev Fib (X : SchFT R) := Cell.single (X.baseChange (Sp.map j))

abbrev YHom (Λ : Type) [CommRing Λ] :=
  (Cell.single (U.fiber j)).HB (Sp.pt s) Λ i →ₗ[Λ]
    (Fib j (Test.standard R U.r).obj).HB (Sp.pt s) Λ i

abbrev pullFib (Λ : Type) [CommRing Λ] {X Y : SchFT R} (f : X ⟶ Y) :
    (Fib j Y).HB (Sp.pt s) Λ i →ₗ[Λ] (Fib j X).HB (Sp.pt s) Λ i :=
  Cell.pullS (SFT.anFunctor (Sp.pt s)) Λ i (Cell.singleMap (f.baseChange _))

section
variable (n : ℕ)

open Effective

def NhdRel (x : (Cell.single (U.fiber j)).HB (Sp.pt s) (ZMod n) i)
    (y : (Fib j (Test.standard R U.r).obj).HB (Sp.pt s) (ZMod n) i) : Prop :=
  ∃ (V : AP R) (f : V.obj ⟶ U.src.obj), IsNeighborhood p f.hom ∧
    pullFib j s i _ f x = pullFib j s i _ (f ≫ U.f) y

def YBSpec (g : YHom j s U i (ZMod n)) : Prop :=
  ∀ x y, NhdRel j s U i n x y ↔ g x = y

open Classical in
def YB : YHom j s U i (ZMod n) :=
  if h : ∃ g, YBSpec j s U i n g then h.choose else 0

lemma YB_good (h : ∃ g, YBSpec j s U i n g) :
    YBSpec j s U i n (YB j s U i n) := by
  rw [YB, dite_eq_left h]; exact h.choose_spec

end

variable (l : ℕ) [Fact l.Prime]

def YZSpec (g : YHom j s U i ℤ_[l]) : Prop :=
  ∀ a x,
    Cell.coeffB _ _ _ (PadicInt.toZModPow a) (g x) =
      YB j s U i (l^a) (Cell.coeffB _ _ _ (PadicInt.toZModPow a) x)

open Classical in
def YZ : YHom j s U i ℤ_[l] :=
  if h : ∃ g, YZSpec j s U i l g then h.choose else 0

lemma YZ_good (h : ∃ g, YZSpec j s U i l g) :
    YZSpec j s U i l (YZ j s U i l) := by
  rw [YZ, dite_eq_left h]; exact h.choose_spec

def YQSpec (g : YHom j s U i ℚ_[l]) : Prop :=
  ∀ x,
    Cell.castB _ _ _ ℤ_[l] ℚ_[l] (YZ j s U i l x) =
      g (Cell.castB _ _ _ ℤ_[l] ℚ_[l] x)

open Classical in
def YQ : YHom j s U i ℚ_[l] :=
  if h : ∃ g, YQSpec j s U i l g then h.choose else 0

lemma YQ_good (h : ∃ g, YQSpec j s U i l g) :
    YQSpec j s U i l (YQ j s U i l) := by
  rw [YQ, dite_eq_left h]; exact h.choose_spec

attribute [irreducible] YB YZ YQ

structure Works : Prop where
  B {n : ℕ} (hn : ¬ p ∣ n) : YBSpec j s U i n (YB j s U i n)
  Z {l : ℕ} [Fact l.Prime] (hl : l ≠ p) : YZSpec j s U i l (YZ j s U i l)
  Q {l : ℕ} [Fact l.Prime] (hl : l ≠ p) : YQSpec j s U i l (YQ j s U i l)

class YLaw : Prop where
  works {R k : Type} [CommRing R] [Field k] {p : ℕ} [Fact p.Prime]
    {j : R →+* k} (hj : IsVal p j) (s : k →+* ℂ) (U : Test R p) (i : ℤ) :
    Works j s U i

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
