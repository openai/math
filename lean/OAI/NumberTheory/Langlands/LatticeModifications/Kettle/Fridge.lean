module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Meal
public import OAI.NumberTheory.Langlands.LatticeModifications.Rect
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook
public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook
public import OAI.NumberTheory.Langlands.LatticeModifications.ContactTake

/-!
Burner law for the twinned patch.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle

open Topology.Langlands
open AG Space Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}

open Link
attribute [local instance_reducible] Roster.duo

variable {L : Patch l}

variable [GenericKit.{0}] {N : LabelKit} {R : RateAtlas N} [Serre.Available.{0}]

section
variable {h : L.Fit} {fan : Fan h.shape} {w : fan.Wrap} {O : Layer h.shape}
  {hh : (1 : ℕ∞) ≤ O.level} {I : Type} {b : I → Wall.Badge h.shape (l.roster Unit).home}
  {K : Type} [Fintype K] [Fintype I]

def Meal.Heats (M : Meal w hh b K) (f : Fleet R p) (s : Spark l) (d : fan.Dial)
    (a depth D : ℝ) : Prop :=
  ∀ {e : ℝ}, 0 ≤ e → 0 ≤ 1-e-e^2 → ∀ (z : ℝ)
    {δ : ℝ}, δ ≤ D →
    ∀ {ι : Type} {y} {U : UFrame ι} [U.CI] {r : Station ι l y} {A} (T : f.Round ι)
      (_ : r.Valid U A) (g : L.Around depth δ r A)
      (hv : T.Valid r U A) (v : Viewport U) (_ : ∀ i, v.width i = 1)
      (del : L.Deletion r A δ (1-a)),
    let c := r.capsule T.D (f.gears S.chassis) del.keep A
    ∀ valid, Catkin.Artifact g
      ((T.cap r A).book hv v).book.surface
      ((c.book valid v).book.surface)
      (slate h M.g) (s.v/4) z e (M.margin s) M.H
      (r.s0.sigma A * M.charge s d e)

end

def High (f : Fleet R p) {h : L.Fit} {fan : Fan h.shape}
    (w : fan.Wrap) (d : fan.Dial) (n : ℕ) : Prop :=
  ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ depth > 0, ∃ s : Spark l, s.v ≤ depth ∧ ∃ D > 0,
    ∀ k, n ≤ k →
    let O := Layer.plain h.shape k
    ∀ hh : (1 : ℕ∞) ≤ O.level, ∀ {I : Type} [Fintype I] (b : I → _), Orchard b k →
    ∃ r > 0, ∀ {K : Type} [Fintype K] (M : Meal w hh b K),
      M.Prepared s r → M.Heats f s d a depth D

structure Ready (f : Fleet R p) {h : L.Fit} {fan : Fan h.shape}
    (w : fan.Wrap) (d : fan.Dial) (n : ℕ) : Prop where
  level (k) : (Layer.plain h.shape k).Valid
  seasons (k) : n ≤ k → let O := Layer.plain h.shape k
    ∀ hh : (1 : ℕ∞) ≤ O.level,
      (w.sailModel O hh).Season h.shape.sailDim ∧
      (w.yachtModel O hh).Season h.shape.dim
  co (b : Wall.Badge h.shape (l.roster Unit).home) : IsCO (tamper b)
  high : High f w d n

def Fridge (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {L : Patch l} (h : L.Fit) (fan : Fan h.shape),
  ∃ (w : fan.Wrap) (d : fan.Dial) (n : ℕ), Ready f w d n

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle
