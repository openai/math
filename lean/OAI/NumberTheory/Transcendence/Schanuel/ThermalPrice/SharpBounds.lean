module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Words
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade

/-!
## Sharpening ordinary sums, including the heat-free dyadic rule
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable [Fintype I] [Nonempty I] [Fintype X] [Fintype Y]

lemma cold_blend [Nonempty X] (hv : v.Tight) (hL : LX.supp ⊆ s) (x : I → X → K)
    (h : ∀ i, cold v LX (x i) ≤ 1) :
    cold v LX (∑ i, x i) ≤ (Fintype.card I : ℝ) ^ width s := by
  obtain ⟨i,hi⟩ := v.sum hL (fun j => K.subtype ∘ x j)
  unfold cold
  rw [show K.subtype ∘ ∑ i, x i = ∑ i, K.subtype ∘ x i by ext; simp]
  refine hi.trans ?_
  rw [hv.overhead,mul_comm (width s),Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),rpow_bits]
  exact mul_le_of_le_one_left (by positivity) (h i)

variable [NumberField K]

omit [Nonempty I] in
lemma safe_blend (M : I → Matrix X Y K) (h : ∀ i, Safe c (M i) 1) (t : ℝ) :
    ∃ b, Safe c (∑ i, M i) b ∧ b ^ t = (Fintype.card I : ℝ) ^ heat c t := by
  cases c with
  | none =>
    refine ⟨1, ⟨zero_le_one, fun j k => ?_⟩, by simp [heat]⟩
    rw [Matrix.sum_apply]
    exact dy_sum zero_le_one (fun i => (h i).2 j k)
  | some σ =>
    refine ⟨_, ?_, rfl⟩
    rw [Safe, show (∑ i, M i).map σ = ∑ i, (M i).map σ by ext; simp [Matrix.sum_apply]]
    convert Op.sum Finset.univ (fun i (_ : i ∈ Finset.univ) =>
      show Op _ _ from h i) using 1
    simp

namespace LocalPrice

variable (P : LocalPrice v c t)

lemma shuffle [Nonempty X] (hv : v.Tight) (hL : LX.supp ⊆ s) (hu : width s + heat c t ≤ u)
    (x : X → K) (y : I → X → K)
    (h : ∀ i, ∃ e : Equiv.Perm X, LX.Local LX e ∧ ∀ j, y i j = x (e j)) :
    P.ρ LX (∑ i, y i) ≤ P.ρ LX x * (Fintype.card I : ℝ) ^ u := by
  choose e hl he using h
  let M (i) := policy K (e i)
  obtain ⟨b,hb,eb⟩ := safe_blend M (fun i => .policy c (e i).injective) t
  have hc : cold v (LX.prod LX) (vec (∑ i, M i)) ≤ (Fintype.card I : ℝ) ^ width s := by
    rw [show vec (∑ i, M i) = ∑ i, vec (M i) by ext; simp [vec, Matrix.sum_apply]]
    exact cold_blend hv ((LX.supp_prod _).trans (Set.union_subset hL hL)) _
      (fun i => cold_pure v (policy_pure (hl i)))
  have ok : (∑ i, M i) *ᵥ x = ∑ i, y i := by
    rw [Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun i _ =>
      (policy_apply _ _).trans (funext (he i)).symm
  refine (P.pay (.sure _ hc hb ok)).trans ?_
  rw [eb, ← Real.rpow_add (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Fintype.card_pos) hu)
    (P.nn ..)

lemma sharpen (hv : v.Tight) (hw : 0 < w) (h : P.Weak w) : P.TriangleBound := by
  intro A _ _ L s u hu hu' hL x y
  let := Fintype.ofFinite A
  have high := P.high L ![x,y] hu hw (fun n => h (L.pow n))
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at high
  refine high fun n f => ?_
  let : Nonempty (Profile.fiber f) := ⟨⟨f,rfl⟩⟩
  exact P.shuffle hv ((L.supp_pow _).trans hL) hu' (word ![x,y] f)
    (fun g : Profile.fiber f => word ![x,y] g.val)
    (fun g => word_equiv _ _ g.property.symm)

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
