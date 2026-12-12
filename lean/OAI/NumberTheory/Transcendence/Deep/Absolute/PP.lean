module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Tensor
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.BD
public import OAI.NumberTheory.Transcendence.Deep.Et.Along
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HD

/-!
# Comparison interface

`PP` is the function type for a family of p-adic comparison maps
on cells, from de Rham to étale with `BDPlus` coefficients. We have
in mind just *one* comparison (later `comparisonPP`, via logarithmic
crystalline cohomology), but parameterize statements over `pp : PP`
for modularity.

We also have `pp.full`, the same with `BD` coefficients.

Here `pp.Core` records some basic properties; later `pp.Spec` extends to
the main properties, and `pp.Model` including integral comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep
open Arith.Local AlgebraicGeometry

/-- Type for p-adic comparison on cells. -/
abbrev PP := ∀ (p : ℕ) [Fact p.Prime] (X : Cell (SchFT (Qpbar p))) (i : ℤ),
  X.HD i → BDPlus p ⊗[ℚ_[p]] X.ET p i

namespace PP

/-- Same map with values in BD. -/
def full (pp : PP) (p : ℕ) [Fact p.Prime] (X : Cell (SchFT (Qpbar p))) (i : ℤ)
    (x : X.HD i) : BD p ⊗[ℚ_[p]] X.ET p i :=
  tensorCoeff ((BD.inc p).restrictScalars ℚ_[p]) (pp p X i x)

/-- First requirements on the p-adic comparison map. -/
class Core (pp : PP) : Prop where
  add {p : ℕ} [Fact p.Prime] {X : Cell (SchFT (Qpbar p))} {i : ℤ} (x y : X.HD i) :
    pp p X i (x + y) = pp p X i x + pp p X i y
  pull {p : ℕ} [Fact p.Prime] {X Y : Cell (SchFT (Qpbar p))} {i : ℤ}
      (f : X ⟶ Y) (x : Y.HD i) :
    pp p X i (Cell.pullD i f x) =
      (Cell.pullETX (SFT.forget _) p i f).baseChange _ (pp p Y i x)
  shift {p : ℕ} [Fact p.Prime] {X : Cell (SchFT (Qpbar p))} {s j i : ℤ}
      (h : s + j = i) (x : (X.shift s).HD i) :
    pp p X j (X.shiftD h x) =
      (X.shiftETX (SFT.forget _) p h).toLinearMap.baseChange _ (pp p _ i x)
  along {p : ℕ} [Fact p.Prime] {X Y : Cell (SchFT (Qpbar p))} {i : ℤ}
      (g : GQp p) (f : Cell.Along X Y (Sp.map g.toRingHom)) (x : Y.HD i) :
    pp p X i (f.pullD i x) =
      tensorCoeff (BDPlus.act g).toAlgHom ((f.pullET p i).baseChange _ (pp p Y i x))

variable (pp : PP) {p : ℕ} [Fact p.Prime]
variable {X Y : Cell (SchFT (Qpbar p))} {i j s : ℤ}

section
variable [pp.Core]

lemma add (x y : X.HD i) :
    pp p X i (x + y) = pp p X i x + pp p X i y :=
  Core.add x y

lemma zero : pp p X i 0 = 0 := by
  simpa using pp.add (0 : X.HD i) 0

lemma neg (x : X.HD i) : pp p X i (-x) = -pp p X i x := by
  rw [eq_neg_iff_add_eq_zero, ← pp.add, neg_add_cancel, pp.zero]

lemma pull (f : X ⟶ Y) (x : Y.HD i) :
    pp p X i (Cell.pullD i f x) =
      (Cell.pullETX (SFT.forget _) p i f).baseChange _ (pp p Y i x) :=
  Core.pull f x

lemma shift (h : s + j = i) (x : (X.shift s).HD i) :
    pp p X j (X.shiftD h x) =
      (X.shiftETX (SFT.forget _) p h).toLinearMap.baseChange _ (pp p _ i x) :=
  Core.shift h x

lemma along (g : GQp p) (f : Cell.Along X Y (Sp.map g.toRingHom)) (x : Y.HD i) :
    pp p X i (f.pullD i x) =
      tensorCoeff (BDPlus.act g).toAlgHom ((f.pullET p i).baseChange _ (pp p Y i x)) :=
  Core.along g f x

lemma full_add (x y : X.HD i) :
    pp.full p X i (x + y) = pp.full p X i x + pp.full p X i y := by
  simp [full, pp.add]

lemma full_zero : pp.full p X i 0 = 0 := by simp [full, pp.zero]

lemma full_neg (x : X.HD i) :
    pp.full p X i (-x) = -pp.full p X i x := by simp [full, pp.neg]

lemma full_pull (f : X ⟶ Y) (x : Y.HD i) :
    pp.full p X i (Cell.pullD i f x) =
      (Cell.pullETX (SFT.forget _) p i f).baseChange _ (pp.full p Y i x) := by
  rw [full, full, pp.pull, tensorCoeff_baseChange]

lemma full_shift (h : s + j = i) (x : (X.shift s).HD i) :
    pp.full p X j (X.shiftD h x) =
      (X.shiftETX (SFT.forget _) p h).toLinearMap.baseChange _ (pp.full p _ i x) := by
  rw [full, full, pp.shift, tensorCoeff_baseChange]

lemma full_along (g : GQp p) (f : Cell.Along X Y (Sp.map g.toRingHom)) (x : Y.HD i) :
    pp.full p X i (f.pullD i x) =
      tensorCoeff (BD.act g).toAlgHom ((f.pullET p i).baseChange _ (pp.full p Y i x)) := by
  let k := (BD.inc p).restrictScalars ℚ_[p]
  have e : k.comp (BDPlus.act g).toAlgHom = (BD.act g).toAlgHom.comp k :=
    AlgHom.ext fun _ => (BD.act_inc ..).symm
  rw [full, full, pp.along, ← tensorCoeff_comp, e, tensorCoeff_comp, tensorCoeff_baseChange]

end

/-- Linearity. -/
class Scalar (pp : PP) : Prop extends Core pp where
  smul {p : ℕ} [Fact p.Prime] {X : Cell (SchFT (Qpbar p))} {i : ℤ}
      (a : Qpbar p) (x : X.HD i) :
    pp p X i (a • x) = a • pp p X i x

/-- Unfiltered linear comparison isomorphism. -/
class Basic (pp : PP) : Prop extends Scalar pp where
  isBC (p : ℕ) [Fact p.Prime] (X : Cell (SchFT (Qpbar p))) (i : ℤ) :
    IsBC (algebraMap (Qpbar p) (BD p)) (pp.full p X i)

section
variable [pp.Scalar]

lemma smul (a : Qpbar p) (x : X.HD i) :
    pp p X i (a • x) = a • pp p X i x :=
  Scalar.smul a x

variable (p X i) in
def linear : X.HD i →ₗ[Qpbar p] BDPlus p ⊗[ℚ_[p]] X.ET p i where
  toFun := pp p X i
  map_add' := pp.add
  map_smul' := pp.smul

@[simp] lemma linear_apply (x : X.HD i) : pp.linear p X i x = pp p X i x := rfl

lemma full_smul (a : Qpbar p) (x : X.HD i) :
    pp.full p X i (a • x) = a • pp.full p X i x := by
  rw [full, full, pp.smul, ← IsScalarTower.algebraMap_smul (BDPlus p), tensorCoeff_smul,
    AlgHom.restrictScalars_apply, AlgHom.commutes, IsScalarTower.algebraMap_smul]

end

lemma isBC [pp.Basic] (p : ℕ) [Fact p.Prime] (X : Cell (SchFT (Qpbar p))) (i : ℤ) :
    IsBC (algebraMap (Qpbar p) (BD p)) (pp.full p X i) :=
  Basic.isBC p X i

end PP
end OAI.NumberTheory.Transcendence.Deep
