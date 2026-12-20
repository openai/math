module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.Module.Hom


@[expose] public section

noncomputable section

namespace SAV.Selmer

open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime] (S : Type*) [AddCommGroup S]

/-- ℤ_p as a submodule of ℚ_p. -/
def integers : Submodule ℤ_[p] ℚ_[p] := LinearMap.range (Algebra.linearMap ℤ_[p] ℚ_[p])

/-- ℚ_p/ℤ_p. -/
abbrev QpZp := ℚ_[p] ⧸ integers p

/-- Class of p^(-n). -/
def basic (n : ℕ) : QpZp p := (integers p).mkQ ((p : ℚ_[p]) ^ n)⁻¹

def corank := Module.rank ℤ_[p] (S →+ QpZp p)

/-- Tate module. -/
def Tp := QpZp p →+ S

instance : AddCommGroup (Tp p S) := inferInstanceAs <| AddCommGroup (QpZp p →+ S)

instance : Module ℤ_[p] (Tp p S) :=
  let op : ℤ_[p] →+* ℤ_[p]ᵈᵐᵃ := (RingEquiv.toOpposite ℤ_[p]).toRingHom
  Module.compHom (QpZp p →+ S) op

variable {p S}

def Tp.asHom : Tp p S ≃+ (QpZp p →+ S) := AddEquiv.refl _

theorem Tp.smul_apply (a : ℤ_[p]) (t : Tp p S) (x : QpZp p) :
    Tp.asHom (a • t) x = Tp.asHom t (a • x) :=
  rfl

variable (p)

def Tp.map {T : Type*} [AddCommGroup T] (f : S →+ T) : Tp p S →ₗ[ℤ_[p]] Tp p T where
  toFun t := Tp.asHom.symm (f.comp (Tp.asHom t))
  map_add' _ _ := Tp.asHom.injective (AddMonoidHom.ext fun _ => f.map_add _ _)
  map_smul' _ _ := rfl

variable (S)

/-- Rational Tate module. -/
abbrev Vp := ℚ_[p] ⊗[ℤ_[p]] Tp p S

variable {S}

def Vp.map {T : Type*} [AddCommGroup T] (f : S →+ T) : Vp p S →ₗ[ℚ_[p]] Vp p T :=
  (Tp.map p f).baseChange ℚ_[p]

/-- For `K : ℚ_p/ℤ_p ⊗ M → S`, send `m` to `d ↦ K(d ⊗ m)`. -/
def pointTate {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    (K : QpZp p ⊗[ℤ] M →+ S) (m : M) : Tp p S :=
  Tp.asHom.symm <| K.comp <| ((TensorProduct.mk ℤ _ _).flip m).toAddMonoidHom

/-- Divisibility as abelian group. -/
def IsDivisible (H : AddSubgroup S) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ x ∈ H, ∃ y ∈ H, n • y = x

end SAV.Selmer
