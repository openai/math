module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Packet
public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.ArithmeticGeometry.Langlands.ZpMatRep
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Packet’s arithmetic registry
-/

@[expose] public noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Packet

open ArithmeticGeometry.Langlands

variable (P : Packet)

abbrev Y (M : ℕ) := P.ι → P.W M
abbrev Pair (M : ℕ) := P.Y M × P.W M

def reveal (M : ℕ) (x : ℝ) (β : P.G M) (w : P.Pair M) : P.W M :=
  P.raw M .low x β ⬝ᵥ w.1 + w.2

def complement (M : ℕ) (x : ℝ) (β : P.G M) (w : P.Pair M) : P.Y M :=
  w.1 - w.2 • P.raw M .high x β

/-- A surjective read whose partition can be obtained from a surjective additive
read with additive dependence on a matrix of the registry. -/
def Admits {M : ℕ} {V : Type} [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : ZpMatRep p (AbsGal ℚ) ι)
    (f : P.G M → P.Pair M → V) : Prop :=
  ∃ L : Matrix ι ι (ZMod (p ^ k M)) →+ (P.Pair M →+ V),
    ∀ g : AbsGal ℚ,
      let a := L (R.red (k M) g)
      let b := f ((P.F M).proj g)⁻¹
      Function.Surjective a ∧ Function.Surjective b ∧ ∀ w w', a w = a w' ↔ b w = b w'

/-- Connection of the packet to ordinary arithmetic: steps coincide up to
conjugacy with Frobenius motions, and each reading is wound on coefficients of one
effective representation. -/
structure Registry [PeriodRings] where
  ix : Type
  [finite : Fintype ix]
  [decEq : DecidableEq ix]
  ℓ : ℕ
  [prime : Fact ℓ.Prime]
  res : (resChar P.K).val = ℓ
  rep : ZpMatRep ℓ (AbsGal ℚ) ix
  geometric : rep.barRep.Geometric
  effective : rep.barRep.Effective
  disc : ∀ᶠ M in atTop, Real.log (NumberField.rootDiscr (P.F M)) ≤ (M : ℝ) ^ 110
  degree : ∀ᶠ M in atTop, Real.log (P.F M).d ≤ (M : ℝ) ^ 110
  unram (M : ℕ) (v : FinPlace (P.F M)) (h : v.p ∈ P.sig.good) : v.ramIdx ℚ = 1
  frob (M : ℕ) (v : FinPlace (P.F M)) (h : v.p ∈ P.sig.good) :
    IsConj (P.step M v.p) (v.arFrob ℚ)
  carries (M : ℕ) (g h : AbsGal ℚ) :
    (P.F M).proj g = (P.F M).proj h → rep.red (k M) g = rep.red (k M) h
  reveal (M : ℕ) (x : ℝ) : P.Admits rep (P.reveal M x)
  complement (M : ℕ) (x : ℝ) : P.Admits rep (P.complement M x)

attribute [instance] Registry.finite Registry.decEq Registry.prime

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Packet
