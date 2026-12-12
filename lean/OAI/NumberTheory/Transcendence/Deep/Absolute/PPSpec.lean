module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPTrunc
public import OAI.NumberTheory.Transcendence.Deep.Et.CupMore
public import OAI.NumberTheory.Transcendence.Geo.Deligne.AlgHodge
public import OAI.NumberTheory.Transcendence.Deep.Leading.DlogD
public import OAI.NumberTheory.Transcendence.Geo.Cycle.Et
public import OAI.NumberTheory.Transcendence.Geo.Deligne.CrossD
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateCyclo

/-!
# Properties of the p-adic comparison

`Spec` collects:

* Linearity, functoriality in cells, compatibility with Galois, products,
  unit, shifts.
* Tate normalization (using the convention in which the comparison of
  dlog carries a **minus** sign, for our choice of Kummer class).
* Filtered isomorphism, expressed as: isomorphism after extending scalars
  to BD; the L-th de Rham filtration maps into the L-th period filtration;
  and the classes divided through by the corresponding powers of t
  generate over BDPlus.

`Weak` collects just some of the easier-to-prove properties, to facilitate
the construction. It doesn't even require linearity over Qpbar (it does require
additivity). We later prove that the rest follow.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct MonoidalCategory

namespace OAI.NumberTheory.Transcendence.Deep.PP
open Arith.Local

/-- Properties without reference to isomorphy or linearity. -/
class Weak (pp : PP) : Prop extends Core pp where
  cross {p : ℕ} [Fact p.Prime] {X Y : Cell (SchFT (Qpbar p))} {i j k : ℤ}
      (h : i+j=k) (x : X.HD i) (y : Y.HD j) :
    pp p _ _ (Cell.crossD h x y) =
      tensorPair _ (Cell.crossET p h) (pp p _ _ x) (pp p _ _ y)
  filtered {p : ℕ} [Fact p.Prime] {X : Cell (SchFT (Qpbar p))} {i : ℤ}
      (e : Cyclo p (integers ℂ_[p])) (L : ℕ) {x} (hx : x ∈ X.FD i L) :
    ∃ y, pp p _ _ x = BPos.t e ^ L • y
  tate {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    pp p _ _ (Gm.dlogD (Qpbar p)) =
      (-BPos.t (tateCycloCp p ι)) ⊗ₜ[ℚ_[p]] (1 ⊗ₜ[ℤ_[p]] Gm.kummerZ ι p)

/-- Functorial filtered comparison. -/
class Spec (pp : PP) : Prop extends Basic pp, Weak pp where
  unit (p : ℕ) [Fact p.Prime] :
    pp p (𝟙_ _) _ (Cell.unitD (Qpbar p) 1) = 1 ⊗ₜ[ℚ_[p]] Cell.oneETX (SFT.forget _) p
  span {p : ℕ} [Fact p.Prime] (e : Cyclo p (integers ℂ_[p]))
      (X : Cell (SchFT (Qpbar p))) (i : ℤ) :
    Submodule.span (BDPlus p) {y | ∃ L : ℕ, ∃ x ∈ X.FD i L,
      pp p _ _ x = BPos.t e ^ L • y} = ⊤

/-- Passing from the more elementary comparison properties to
full filtered comparison. -/
class Strengthening : Prop where
  spec (pp : PP) : pp.Weak → pp.Spec

variable (pp : PP) {p : ℕ} [Fact p.Prime] {X Y : Cell (SchFT (Qpbar p))} {i j k : ℤ}

section
variable [pp.Weak]

lemma cross (h : i+j=k) (x : X.HD i) (y : Y.HD j) :
    pp p _ _ (Cell.crossD h x y) =
      tensorPair _ (Cell.crossET p h) (pp p _ _ x) (pp p _ _ y) :=
  Weak.cross h x y

lemma filtered (e : Cyclo p (integers ℂ_[p])) (L : ℕ) {x} (hx : x ∈ X.FD i L) :
    ∃ y, pp p _ _ x = BPos.t e ^ L • y :=
  Weak.filtered e L hx

lemma tate (ι : qbar →+* Qpbar p) :
    pp p _ _ (Gm.dlogD (Qpbar p)) =
      (-BPos.t (tateCycloCp p ι)) ⊗ₜ[ℚ_[p]] (1 ⊗ₜ[ℤ_[p]] Gm.kummerZ ι p) :=
  Weak.tate ι

lemma full_cross (h : i+j=k) (x : X.HD i) (y : Y.HD j) :
    pp.full p _ _ (Cell.crossD h x y) =
      tensorPair _ (Cell.crossET p h) (pp.full p _ _ x) (pp.full p _ _ y) := by
  rw [full, pp.cross, tensorCoeff_tensorPair]
  rfl

end

section
variable [pp.Spec]

lemma span (e : Cyclo p (integers ℂ_[p]))
    (X : Cell (SchFT (Qpbar p))) (i : ℤ) :
    Submodule.span (BDPlus p) {y | ∃ L : ℕ, ∃ x ∈ X.FD i L,
      pp p _ _ x = BPos.t e ^ L • y} = ⊤ :=
  Spec.span e X i

variable (p)

lemma unit :
    pp p (𝟙_ _) _ (Cell.unitD (Qpbar p) 1) = 1 ⊗ₜ[ℚ_[p]] Cell.oneETX (SFT.forget _) p :=
  Spec.unit p

lemma full_unit :
    pp.full p (𝟙_ _) _ (Cell.unitD (Qpbar p) 1) = 1 ⊗ₜ[ℚ_[p]] Cell.oneETX (SFT.forget _) p := by
  rw [full,pp.unit,tensorCoeff_tmul,map_one]

end

end OAI.NumberTheory.Transcendence.Deep.PP
