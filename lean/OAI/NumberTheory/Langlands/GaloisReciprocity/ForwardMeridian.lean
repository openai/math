module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import OAI.NumberTheory.Langlands.Mask
public import OAI.NumberTheory.Langlands.LocalDefs
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.ArithmeticGeometry.Langlands.ZpMatRep

/-!
# Meridian: the Gaussian integer character calibration

API giving the characters as in Lemma `lem:threshold-cm`. Uses coefficient prime 5 rather than 3.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open scoped ComplexConjugate
open _root_.NumberField

namespace Meridian
scoped instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
end Meridian
open scoped Meridian

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

/-- Gaussian-integer motion character data. -/
structure Meridian where
  /-- Quadratic mask. -/
  S : OpenSubgroup (AbsGal ℚ)
  index : S.toSubgroup.index = 2
  /-- The phase character. -/
  c : galMask K S →ₜ* ℂ
  norm (g) : ‖c g‖ = 1
  /-- Fixed 5-adic embedding. -/
  eva : GaussianInt →+* ℤ_[5]
  /-- 5-adic characters with a radial correction, used for `|m|≤d`. -/
  b : ℕ → ℤ → (S →ₜ* ℤ_[5]ˣ)
  zero : b 0 0 = 1

namespace Meridian

open ArithmeticGeometry.Langlands

variable {K} (M : Meridian K)

/-- All finitely many angular digits in a single effective representation over ℚ. -/
structure Book [PeriodRings] (D : ℕ) where
  Ix : Type
  [finite : Fintype Ix]
  [decEq : DecidableEq Ix]
  rep : ZpMatRep 5 (AbsGal ℚ) Ix
  geometric : rep.barRep.Geometric
  effective : rep.barRep.Effective
  has {d : ℕ} (hd : d ≤ D) (m : ℤ) (hm : |m| ≤ d) :
    ∃ i, ∀ g : M.S, rep g.val i i = M.b d m g
  kernel (g : AbsGal ℚ)
    (mem : ∀ x, x * g * x⁻¹ ∈ M.S)
    (triv : ∀ d ≤ D, ∀ (m : ℤ), |m| ≤ d → ∀ x,
      M.b d m ⟨x * g * x⁻¹, mem x⟩ = 1) :
    rep g = 1

attribute [instance] Book.finite Book.decEq

/-- Orientation at infinity. -/
structure Oriented {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsArch L]
    (α : LocalWeil L → K) : Prop where
  j : α (LocalWeil.j L) ∉ galMask K M.S
  mem (z : ℂˣ) : α (LocalWeil.ofComplex L z) ∈ galMask K M.S
  arch (z : ℂˣ) : M.c ⟨_, mem z⟩ = (z : ℂ) / conj (z : ℂ)

structure Valid [Stabilizers K] [PeriodRings] : Prop where
  book (D : ℕ) : Nonempty (M.Book D)
  compare (x : PlacePt K) (v : FinPlace ℚ) (hv : x.rational = v) (h5 : v.p.val ≠ 5)
    (t : Multiplicative ℝ) (ht : 0 ≤ t.toAdd)
    (g : galMask K M.S) (hg : (t, g.val) ∈ x.D)
    (d : ℕ) (m : ℤ) (hm : |m| ≤ d) :
    ∃ a : GaussianInt,
      (a : ℂ) = Real.exp (d * t.toAdd) * M.c g ^ m ∧
      M.eva a = M.b d m (galMask.gal K M.S g)

end Meridian

class HasMeridian [Stabilizers K] [FullLocal K] [PeriodRings] : Prop where
  exists_meridian {v : InfinitePlace ℚ} (P : Prolong K (.id ℚ) v) :
    ∃ M : Meridian K, M.Valid ∧ M.Oriented (fun w => (P.locInf w).2.val)

end OAI.NumberTheory.Langlands.GaloisReciprocity
