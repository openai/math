module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

/-!
# Signet: precisely one trait parameterization

Fixed classical parameter, static polynomial tags and precision.
Assigns Ordnance for any chamber and floor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

open Polynomial

def lockAt {G : Ground} (K : FieldOver G) (z : Tag G.p K.K)
    (t : unitBall K.K) (q : G.k[X]) (N : Option ℕ+) : Prop :=
  ∃ e : unitBall K.K, z.α = G.p -
    WittVector.teichmuller G.p (aeval t q + Precision.power t N * e)

@[ext]
structure Signet (l : S.Scope p) (I : Type) where
  t : unitBall l.field.K
  nonzero : t ≠ 0
  small : ‖t‖ < 1
  q : I → S.clock.Panel → l.ground.k[X]
  vanish (i j) : (q i j).eval 0 = 0
  N : I → S.clock.Panel → Option ℕ+

namespace Signet

variable {l : S.Scope p} {I : Type} (b : Signet l I)

def depth : ℝ := -Real.log ‖b.t‖

theorem positive : 0 < b.depth :=
  neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr b.nonzero) b.small)

/-- Meets all precisions (given the static tags). -/
def Fits (z : I → S.clock.Panel → StringTag p) : Prop :=
  ∀ i j, lockAt l.field (z i j) b.t (b.q i j) (b.N i j)

def FiniteTest : Prop := ∀ i j, (b.N i j).isSome

def Exact : Prop := ∀ i j, b.N i j = none

/-- Precision beyond e. -/
def Deep (i : I) (j : S.clock.Panel) (e : ℕ) : Prop :=
  ∀ n, b.N i j = some n → e < (n : ℕ)

/-- Cross-precision gap. -/
def Splits (i : I) (x y : S.clock.Panel) (e : ℕ+) : Prop :=
  X ^ e.1 ∣ b.q i x ∧ X ^ e.1 ∣ b.q i y ∧
    (b.q i x).coeff e.1 ≠ (b.q i y).coeff e.1 ∧ b.Deep i x e ∧ b.Deep i y e

def Opens (g : Rise l I) : Prop :=
  ∀ i, (g.y i).Ordinary ∨ ∃ x y e,
    (g.y i).Adjacent x y ∧ b.Splits i (.inl x) (.inl y) e

theorem opens_of_ordinary {g : Rise l I} (h : g.Ordinary) : b.Opens g :=
  fun i => .inl (h i)

/-- Precompose slots. -/
def along {J} (f : J → I) : Signet l J where
  t := b.t
  nonzero := b.nonzero
  small := b.small
  q j := b.q (f j)
  vanish _ := b.vanish _
  N j := b.N (f j)

variable [Fintype I] [DecidableEq I]
  (g : Rise l I) (d : I → Bool)

abbrev polyLaw : Trait (g.shape d) where
  q j := b.q (g.panel d j).1 (g.panel d j).2
  vanishes _ := b.vanish _ _

abbrev precision : Precision (g.shape d) :=
  fun j => b.N (g.panel d j).1 (g.panel d j).2

abbrev ord (m : ℕ) : Ordnance (g.shape d) where
  D := l.setting I
  T := b.polyLaw g d
  N := b.precision g d
  floor := m
  depth := b.depth
  positive := b.positive

theorem active (m) (z : g.Tags) (h : b.Fits z) :
    (b.ord g d m).Active (g.scene d z) b.t where
  nonzero := b.nonzero
  small := b.small
  depth := rfl
  compatible := ⟨fun j => (h (g.panel d j).1 (g.panel d j).2).choose,
    fun j => (h (g.panel d j).1 (g.panel d j).2).choose_spec⟩

end Signet

/-- A stamped signet. Intended to be used on the `base` chamber (`false`). -/
@[ext]
structure Diadem {l : S.Scope p} {I : Type} (g : Rise l I) where
  stamp : Signet l I
  floor : ℕ

namespace Diadem

variable {l : S.Scope p} {I : Type} {g : Rise l I} (D : Diadem g)

abbrev Fits (z : g.Tags) := D.stamp.Fits z

abbrev Opens := D.stamp.Opens g

variable [Fintype I] [DecidableEq I]

abbrev ord (d : I → Bool) := D.stamp.ord g d D.floor

abbrev A := D.ord g.base

abbrev Rig := D.A.Rig

end Diadem

end OAI.NumberTheory.Langlands.LatticeModifications
