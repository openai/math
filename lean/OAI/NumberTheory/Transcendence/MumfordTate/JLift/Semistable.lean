module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.BC
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Semistability, crystalline periods

Definitions only.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open Arith.Local Matrix

variable {p : ℕ} [Fact p.Prime]

local notation "O" => integers ℂ_[p]

structure PRoots (p : ℕ) [Fact p.Prime] where
  z : ℕ → integers ℂ_[p]
  start : z 0 = p
  compat : ∀ n, z (n+1) ^ p = z n

/-- [p♭]/p − 1. -/
def PRoots.param (r : PRoots p) : BD p :=
  BT.toBD p (BT.of ⊤ (Ainf.teich (Tilt.tilt r.z r.compat))) / p - 1

/-- Log([p♭]/p), branch log(p)=0. -/
def PRoots.IsLog (r : PRoots p) (x : BD p) : Prop :=
  ∀ n : ℕ, x - (∑ i ∈ Finset.range n, (-1:BD p)^i * r.param^(i+1) / (i+1))
    ∈ BD.fil p (n+1)

/-- Fontaine's semistable period ring B_st, in B_dR.
Adjoin the period log([p♭]/p) for compatible roots p♭ of p.
Take all choices (any one suffices). -/
def BS (p : ℕ) [Fact p.Prime] : Subalgebra ℚ_[p] (BD p) :=
  BC p ⊔ Algebra.adjoin ℚ_[p] {x : BD p | ∃ r : PRoots p, r.IsLog x}


variable {n : Type} [DecidableEq n] [Fintype n]

/-- Matrix has entries and inverse entries in B. -/
def GLIn {R : Type*} [CommRing R] (B : Set R) (x : GL n R) : Prop :=
  (∀ i j, x.val i j ∈ B) ∧ ∀ i j, (x⁻¹).val i j ∈ B

/-- The representation is B-trivial: B ⊗ V admits a Galois-fixed
basis. Use `BC` for crystalline, `BS` for semistable. -/
def BTrivial (B : Subalgebra ℚ_[p] (BD p))
    {H : Subgroup (GQp p)} (ρ : H → GL n ℚ_[p]) : Prop :=
  ∃ X : GL n (BD p), GLIn B X ∧
    ∀ g : H, GeneralLinearGroup.map (algebraMap ℚ_[p] (BD p)) (ρ g) *
      GeneralLinearGroup.map (BD.act g.val).toAlgHom.toRingHom X = X

/-- Crystalline integral image. -/
def ACBD (p : ℕ) [Fact p.Prime] : Subring (BD p) :=
  ((BT.toBD p).toRingHom.comp BT.inc.toRingHom).range

end OAI.NumberTheory.Transcendence.Deep
