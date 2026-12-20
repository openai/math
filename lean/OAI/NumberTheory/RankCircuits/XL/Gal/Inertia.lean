module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Packet
public import Mathlib.Algebra.FreeAlgebra

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North Filter
open scoped Matrix

variable {p q : Nat.Primes}

/-- Away-prime inertia facts. `laws : LodeLaw r` can be invoked with
e.g. `laws.eigen Y`. -/
structure LodeLaw (r : LRes p q) : Prop where
  /-- The wild image doesn't change on reduction. -/
  wild_iff (Y : Lifting r) {w} (hw : w ∈ wild q) :
    Y.rho w = 1 ↔ r.rho w = 1
  /-- Ruling out nontrivial unipotent wild action. -/
  wild_rigid (Y : Lifting r) {w} (hw : w ∈ wild q) {k : ℕ}
    (h : (Y.rho w - 1)^k = 0) : Y.rho w = 1
  /-- An eigenpair for the tame inertia generator. -/
  eigen (Y : Lifting r) :
    ∃ θ : QL p, θ ^ (q.val^2 - 1) = 1 ∧ Y.tr (tau q) = θ + θ⁻¹ ∧
      ∃ v, v ≠ 0 ∧ Y.rho (tau q) *ᵥ v = θ • v
  tame_match (Y Z : Lifting r) (ht : r.Tame) :
    Y.profile = Z.profile ↔ Y.tr (tau q) = Z.tr (tau q)
  tame_two (Y : Lifting r) (ht : Y.Tame) (h : Y.tr (tau q) = 2) :
    Y.profile = (fun _ => 2) ∧ Y.HasInv
  two_inv (Y : Lifting r) (h : Y.profile = fun _ => 2) : Y.HasInv
  two_st (Y : Lifting r) (h : Y.profile = fun _ => 2) (hu : ¬Y.Ur) : Y.St
  /-- Frobenius scales columns of the monodromy matrix. -/
  st_column (Y : Lifting r) {s} (h : Y.StSign s) :
    Y.rho (frob q) * (Y.rho (tau q) - 1) =
      (((s : ℤ) : QL p) * q.val) • (Y.rho (tau q) - 1)
  /-- Interface Ur/St when residual unramified. -/
  interface (Y : Lifting r) (hu : r.Ur) (hy : Y.Solid) {s} (hs : Y.StSign s) :
    ∃ Z : Lifting r, Z.Solid ∧ Z.Ur ∧ Z.StSign s
  /-- Isolate a profile by a polynomial in traces. -/
  selector (Y : Lifting r) (hy : Y.Solid) :
    ∃ P : FreeAlgebra ℤ_[p] (GLoc q), ∀ Z : Lifting r,
      FreeAlgebra.lift ℤ_[p] Z.tr P ≠ 0 ↔ Z.profile = Y.profile
  solid_ur (Y : Lifting r) (hy : Y.Solid) (hu : r.Ur) (hf : Y.FinIn) : Y.Ur
  scalar (hm : r.Mild) (hs : r.ScalarI) : r.Ur
  dichotomy (Y : Lifting r) (hm : r.Mild) : Y.FinIn ∨ Y.Strict
  match_five (hp : p.val = 5) (hm : r.Mild) (hs : ¬r.ScalarI)
    (Y Z : Lifting r) (hy : Y.Solid) (hz : Z.Solid) : Y.profile = Z.profile
  /-- The one kind of mismatch when comparing with a finite inertia seed at p=3. -/
  mismatch (hp : p.val = 3) (hm : r.Mild) (hs : ¬r.ScalarI)
    (Y Z : Lifting r) (hy : Y.Solid) (hz : Z.Solid) (hf : Y.FinIn)
    (hne : Y.profile ≠ Z.profile) :
    r.Tame ∧ Y.tr (tau q) = -1 ∧ Z.tr (tau q) = 2
  /-- The one possible ambiguity for wild profiles at p=3. -/
  ambiguity (hp : p.val = 3) (hm : r.Mild) (hw : ¬r.Tame)
    (Y : Lifting r) (hy : Y.Solid) :
    q.val = 2 ∧ ∃ i ∈ inertia q, ∀ Z : Lifting r,
      (Z.tr i = 0 ↔ Z.profile = Y.profile) ∧ (Z.tr i ≠ 0 → (Z.tr i)^2 = 3)

class Inertia : Prop where
  laws {p q : Nat.Primes} (hp : 3 ≤ p.val) (hq : q ≠ p) (r : LRes p q) : LodeLaw r

namespace LodeLaw

variable {r : LRes p q}

lemma tame (L : LodeLaw r) (Y : Lifting r) (ht : r.Tame) : Y.Tame :=
  fun w hw => (L.wild_iff Y hw).mpr (ht w hw)

lemma endpoints (L : LodeLaw r) (Y : Lifting r) (hy : Y.Solid) (hm : r.Mild) (hu : r.Ur) :
    Y.Ur ∨ Y.Strict := (L.dichotomy Y hm).imp_left (L.solid_ur Y hy hu)
