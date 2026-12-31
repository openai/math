module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks
public import Mathlib.LinearAlgebra.Pi

/-!
# The unary Pie palette and its effective exposure

The docks group stocks (units of stock may be additive), each
charged in one color. Each dock splits into sockets (summand, variant).
The linear map `hope` sends launch amounts to effective weights on the
marks; in particular filling evenly with given wage-widths f gives the
geometric calibration through the mass jump formula. Launch amounts are
in *wage* units: the conversion from stock uses the amplification factor
to be treated separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F}

structure Garland (a : S.QuakeShape) (sides : Finset Bool) (ι : Type) where
  side : ι → (Marks.single a sides).Side
  color : ι → S.clock.Color

namespace Garland

variable {a : S.QuakeShape} {ss : Finset Bool} {ι : Type}
    (G : Garland a ss ι)

abbrev marks (_G : Garland a ss ι) := Marks.single a ss

structure Good (p : Nat.Primes) : Prop where
  onto : Function.Surjective G.side
  ordered (i) : S.clock.Strict (a.order (G.side i)) (G.color i) ∧
    S.clock.Spread (Digit.logP p) (G.color i)
  cap_ok : S.clock.auxCap.val ≤ Digit.logP p

abbrev Socket (_G : Garland a ss ι) := ι × Option S.clock.Aux × S.clock.Variant

abbrev Cut (k : G.Socket) := a.Horizon (G.side k.1) k.2.1

abbrev atom (k : G.Socket) (w : G.Cut k) : G.marks.Atom :=
  G.marks.usual (G.side k.1) k.2.1 w


def slab (p : Nat.Primes) (k : G.Socket) : G.Cut k → Slab :=
  a.slab p _ (S.clock.variantColor (G.color k.1) k.2.2)

def full (f : ι → ℝ) (k : G.Socket) : ℝ :=
  f k.1 / Fintype.card S.clock.Variant

end Garland
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pie

section
variable {K A : Type} [Fintype K]

/-- Turn launch amounts into a combination of exposures. -/
def mix (x : K → A → ℝ) : (K → ℝ) →ₗ[ℝ] A → ℝ where
  toFun y := ∑ k, y k • x k
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]

lemma mix_apply (x : K → A → ℝ) (y) :
    mix x y = ∑ k, y k • x k := rfl

lemma mix_single [DecidableEq K] (x : K → A → ℝ) (k) :
    mix x (Pi.single k 1) = x k := by
  rw [mix_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_smul]
  · simp

/-- Point mass, a classical version of Pi.single. -/
def point (a : A) : A → ℝ := by
  classical
  exact Pi.single a 1

lemma point_eq [DecidableEq A] (a : A) : point a = Pi.single a 1 := by
  ext b
  by_cases h : b = a <;> simp [point, h]

end

end OAI.NumberTheory.Langlands.LatticeModifications.Pie


namespace OAI.NumberTheory.Langlands.LatticeModifications.Pie

variable {K A : Type} [Fintype K] [Fintype A] {V : Type*} [AddCommGroup V] [Module ℝ V]

def tally (z : A → V) : (A → ℝ) →ₗ[ℝ] V where
  toFun x := ∑ a, x a • z a
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]

lemma tally_apply (z : A → V) (x) : tally z x = ∑ a, x a • z a := rfl

@[simp] lemma tally_point (z : A → V) (a) : tally z (point a) = z a := by
  classical
  rw [tally_apply, point_eq, Finset.sum_eq_single a]
  · simp
  · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_smul]
  · simp

lemma tally_mix (z : A → V) (x : K → A → ℝ) (y) :
    tally z (mix x y) = ∑ k, y k • tally z (x k) := by
  simp [mix_apply]

end OAI.NumberTheory.Langlands.LatticeModifications.Pie

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Garland

open Pie

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {ss : Finset Bool} {ι : Type}
    (G : Garland a ss ι) (p : Nat.Primes)

def exposure (k : G.Socket) : G.marks.Atom → ℝ :=
  ∑ w, (G.slab p k w).mass • point (G.atom k w)

variable [Fintype ι]

/-- Effective weights on atoms. -/
def hope : (G.Socket → ℝ) →ₗ[ℝ] G.marks.Atom → ℝ :=
  mix (G.exposure p)


lemma hope_apply (y) : G.hope p y = ∑ k, y k • G.exposure p k := rfl

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

set_option backward.isDefEq.respectTransparency.types false in
lemma tally_hope (y) (z : G.marks.Atom → V) :
    tally z (G.hope p y) =
    ∑ k, y k • ∑ w, (G.slab p k w).mass • z (G.atom k w) := by
  simp [hope, tally_mix, exposure]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Garland
