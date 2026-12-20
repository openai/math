module
import Mathlib.Algebra.CharP.Algebra
public import OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Basic.Real.Basic
public import OAI.Algebra.Order.MultiplicationBounds

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

namespace Estuary

open IsLocalRing

variable {F K : Type} [Field F] [Field K] (A : ValuationSubring K)

lemma inv_mem_of_unit {x : A} (hx : IsUnit x) : (x : K)⁻¹ ∈ A := by
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
  rw [inv_eq_of_mul_eq_one_right (show (x : K) * y = 1 from congrArg Subtype.val hy)]
  exact y.prop

def basin : Lagoon K (ResidueField A) where
  Res x a := ∃ h, residue A (⟨x,h⟩ : A) = a
  unique' := by rintro _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; rfl
  one := ⟨one_mem A,map_one (residue A)⟩
  sub' := by rintro _ _ _ _ ⟨hx,rfl⟩ ⟨hy,rfl⟩; exact ⟨sub_mem hx hy,by rw [← map_sub]; rfl⟩
  mul' := by rintro _ _ _ _ ⟨hx,rfl⟩ ⟨hy,rfl⟩; exact ⟨mul_mem hx hy,by rw [← map_mul]; rfl⟩
  huge_inv := by
    intro x h
    have hn : x ∉ A := fun hx => h ⟨_,hx,rfl⟩
    refine ⟨(A.mem_or_inv_mem x).resolve_left hn,(residue_eq_zero_iff _).mpr (fun hu => hn ?_)⟩
    exact inv_inv x ▸ (show x⁻¹⁻¹ ∈ A from inv_mem_of_unit A hu)

lemma prolong (f : F →+* K) (V : ValuationSubring F) :
    ∃ A : ValuationSubring K, ∀ x, f x ∈ A ↔ x ∈ V := by
  obtain ⟨A,h,h'⟩ := exists_factor_valuationRing (f.comp (algebraMap V F))
  refine ⟨A, fun x => ⟨fun hx => ?_, fun hx => h ⟨x,hx⟩⟩⟩
  by_cases hz : x = 0
  · rw [hz]; exact zero_mem _
  rcases V.mem_or_inv_mem x with h | hi
  · exact h
  have hu := h'.1 ⟨_,hi⟩ (isUnit_iff_exists_inv.mpr ⟨⟨_,hx⟩,Subtype.ext (by
    change f (x⁻¹) * f x = 1
    rw [← map_mul,inv_mul_cancel₀ hz,map_one])⟩)
  exact inv_inv x ▸ (show x⁻¹⁻¹ ∈ V from inv_mem_of_unit V hu)

def estuaryRing (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) :
    ValuationSubring F where
  carrier := {x | v x ≤ 1}
  mul_mem' hx hy := (map_mul v _ _).le.trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (v.nonneg _) hy)
  add_mem' hx hy := (hv _ _).trans (max_le hx hy)
  neg_mem' hx := (v.map_neg _).le.trans hx
  one_mem' := (map_one v).le
  zero_mem' := (map_zero v).le.trans zero_le_one
  mem_or_inv_mem' x := (le_total (v x) 1).imp id
    (fun h => (map_inv₀ v _).le.trans (inv_le_one_of_one_le₀ h))

lemma estuary {C : Type} [Field C] [CharZero C] (i : C →+* F) (f : F →+* K)
    (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (hi : ∀ x, v (i x) ≤ 1) :
    ∃ (M : Type) (_ : Field M) (_ : CharZero M) (j : C →+* M) (d : Lagoon K M),
      (∀ x, d.Res (f (i x)) (j x)) ∧
      (∀ z a, d.Res (f z) a → a ≠ 0 → v z = 1) := by
  obtain ⟨A,h⟩ := prolong f (estuaryRing v hv)
  change ∀ x, f x ∈ A ↔ v x ≤ 1 at h
  let hf (x) := (h _).mpr (hi x)
  let j := (residue A).comp ((f.comp i).codRestrict A hf)
  refine ⟨_,inferInstance,charZero_of_injective_ringHom j.injective,j,basin A,fun x => ⟨hf x,rfl⟩,
    fun z a hz ha => ?_⟩
  have hne : z ≠ 0 := (map_ne_zero _).mp (hz.ne ha)
  have he := hz.inv ha
  rw [← map_inv₀] at he
  apply le_antisymm ((h _).mp hz.choose)
  have hl := (h _).mp he.choose
  rw [map_inv₀] at hl
  exact (inv_le_one₀ (v.pos hne)).mp hl
