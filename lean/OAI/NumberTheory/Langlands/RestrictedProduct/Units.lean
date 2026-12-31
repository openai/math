module

public import Mathlib.Topology.Algebra.RestrictedProduct.Units

/-!
# Evaluation notation for units of a restricted product

If `x` is a unit of a restricted product, `x i` is its `i`-th component (a unit).
This is just a notational convenience over the Mathlib identification
`RestrictedProduct.unitsEquiv`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RestrictedProduct
open _root_.RestrictedProduct

variable {ι : Type*} {R : ι → Type*} [∀ i, Monoid (R i)]
variable {S : ι → Type*} [Π i, SetLike (S i) (R i)] [∀ i, SubmonoidClass (S i) (R i)]
variable {B : Π i, S i} {𝓕 : Filter ι}

local notation "U" => Πʳ i, [R i, B i]_[𝓕]ˣ

instance : DFunLike U ι (fun i => (R i)ˣ) where
  coe := coeUnits
  coe_injective := by
    intro x y h
    apply Units.ext
    apply RestrictedProduct.ext
    intro i
    exact congrArg Units.val (congrFun h i)

@[simp] theorem units_one_apply (i : ι) : (1 : U) i = 1 := rfl

@[simp] theorem units_mul_apply (x y : U) (i : ι) : (x * y) i = x i * y i := rfl

@[simp] theorem units_val_apply (x : U) (i : ι) : x.val i = (x i).val := rfl

@[simp] theorem units_inv_apply (x : U) (i : ι) : x⁻¹ i = (x i)⁻¹ := rfl

@[simp] theorem units_div_apply (x y : U) (i : ι) : (x / y) i = x i / y i := rfl

@[simp] theorem units_pow_apply (x : U) (n : ℕ) (i : ι) : (x ^ n) i = x i ^ n :=
  map_pow (Units.map (evalMonoidHom R i)) x n

@[simp] theorem units_zpow_apply (x : U) (n : ℤ) (i : ι) : (x ^ n) i = x i ^ n :=
  map_zpow (Units.map (evalMonoidHom R i)) x n

theorem units_eventually (x : U) :
    ∀ᶠ i in 𝓕, x i ∈ (Submonoid.ofClass (B i)).units := (unitsEquiv R x).property

@[simp] theorem unitsEquiv_apply_apply (x : U) (i : ι) :
    unitsEquiv R x i = x i := rfl

@[simp] theorem unitsEquiv_symm_apply_apply
    (x : Πʳ i, [(R i)ˣ, (Submonoid.ofClass (B i)).units]_[𝓕]) (i : ι) :
    (unitsEquiv R).symm x i = x i := rfl

@[simp] theorem mkUnit_apply (x : Π i, (R i)ˣ)
    (hx : ∀ᶠ i in 𝓕, x i ∈ (Submonoid.ofClass (B i)).units) (i : ι) :
    mkUnit x hx i = x i := rfl

end OAI.NumberTheory.Langlands.RestrictedProduct
