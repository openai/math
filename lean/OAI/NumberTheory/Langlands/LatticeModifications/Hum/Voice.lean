module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Mirror
public import OAI.NumberTheory.Langlands.ELength
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.TrimRAM
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Raw voices

Bridge ABI between gadgets and the huge evaluation picture, for
multiplication and corner shifts in Paper 4.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal

variable {I : Type*}

abbrev Wire (g : I → Gear) := ∀ i, (g i).N

variable {g : I → Gear} {X Y Z : Wire g}

abbrev Cut (X : Wire g) := ∀ i, (g i).g.c.Cut (X i)

abbrev Pair (X Y Z : Wire g) := ∀ i, Mor (X i ⊗ₒ Y i) (Z i)

abbrev pair (X Y : Wire g) : Wire g := fun i => X i ⊗ₒ Y i

abbrev carry (a : Cut X) (D : Wire g) : Cut (pair X D) :=
  fun i => (g i).g.c.wr (a i) (D i)

abbrev power (f : Pair X Y Z) (D E : Wire g) :
    Pair (pair X D) (pair Y E) (pair Z (pair D E)) :=
  fun i => Palet.swim (f i) (D i) (E i)

def Light (D : Wire g) : Prop := ∀ i, (g i).g.rank (D i) = 1

variable (U : UFrame I) (m : I → ℝ)

/-- Gain in units of the meter m. Usually m is positive. -/
def gain (v : I → ℝ) : ℝ≥0∞ :=
  (U.ultra.map fun i => ENNReal.ofReal (v i / max (m i) 0)).lim

def edge (a b : Cut X) := gain U m fun i => gap (a i) (b i)


/-- Raw leads inclusion. -/
def Lead (f : Pair X Y Z) (a : Cut X) (b : Cut Y) (c : Cut Z) : Prop :=
  ∀ᶠ i in U.f, (g i).g.c.Leads ((g i).g.rect (a i) (b i)) (f i) (c i)

/-- After trim, the raw inclusion can be arranged. -/
def Trims (mx my mz : I → ℝ) (f : Pair X Y Z) (a : Cut X) (b : Cut Y) (c : Cut Z) : Prop :=
  ∃ a' b' c', edge U mx a a' = 0 ∧ edge U my b b' = 0 ∧ edge U mz c' c = 0 ∧
    Lead U f a' b' c'

variable {C₁ C₂ C₃ : Ac} [Abel C₁] [EMeasured C₁]
  [Abel C₂] [EMeasured C₂] [Abel C₃] [EMeasured C₃]
  {A : C₁} {B : C₂} {C : C₃}

/-- Measurement of a gadget wire as cuts in an evaluation object. -/
structure Voice (X : Wire g) (A : C₁) where
  stamp : Cut X → Sb A
  stamp_inf a b : stamp (a ⊓ b) = stamp a ⊔ stamp b
  stamp_sup a b : stamp (a ⊔ b) = stamp a ⊓ stamp b
  cost (a b) : (elen C₁).eGap (stamp a) (stamp b) = edge U m b a

namespace Voice

variable {U m}

def Tunable (v : Voice U m X A) : Prop :=
  ∀ a : Sb A, v.stamp ⊤ ≤ a → a ≤ v.stamp ⊥ → ∃ r, v.stamp r = a


variable {mx my mz : I → ℝ} (x : Voice U mx X A) (y : Voice U my Y B) (z : Voice U mz Z C)
  (f : Pair X Y Z) (R : RAM (Sb A)ᵒᵈ (Sb B)ᵒᵈ (Sb C)ᵒᵈ)

def Sends : Prop :=
  ∀ a b c, Lead U f a b c → R.rel (x.stamp a) (y.stamp b) (z.stamp c)

def Receives : Prop :=
  ∀ a b c, R.rel (x.stamp a) (y.stamp b) (z.stamp c) → Trims U mx my mz f a b c

end Voice

end OAI.NumberTheory.Langlands.LatticeModifications.Hum
