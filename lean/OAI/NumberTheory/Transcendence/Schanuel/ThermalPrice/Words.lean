module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Triangle

/-!
## Powering and words (as for profiles; cf. `Tensor.Flat.Profile`)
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

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable (P : LocalPrice v c t)

variable {n : ℕ}

abbrev word (x : I → X → K) (f : Fin n → I) := tpi (fun j => x (f j))

variable [Fintype I] (L : Layout Plane X)

omit [Fintype I] in
lemma word_equiv (x : I → X → K) {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n → X), (L.pow n).Local (L.pow n) e ∧
      ∀ i, word x g i = word x f (e i) := by
  obtain ⟨e,he⟩ := perm_of_wordType_eq h
  refine ⟨Equiv.arrowCongr e.symm (Equiv.refl _), (fun _ _ _ h j => h _), fun i => ?_⟩
  symm
  change (∏ j, x (f j) (i (e j))) = ∏ j, x (g j) (i j)
  exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])

abbrev row (x : I → X → K) (a : I → Fin (n+1)) :=
  ∑ g : {g // wordType g = a}, word x g.val

lemma expansion (x : I → X → K) (n : ℕ) :
    tpow (∑ i, x i) n = ∑ a, row x a := by
  unfold row
  rw [Fintype.sum_fiberwise wordType (word x)]
  ext
  simp [word, Fintype.prod_sum]

variable [Finite X]

def pot (x : I → X → K) (u : ℝ) (a : I → Fin (n+1)) :=
  ∑ g : {g // wordType g = a}, P.ρ (L.pow n) (word x g.val) ^ u⁻¹

def charge (x : I → X → K) (u : ℝ) (f : Fin n → I) :=
  P.ρ (L.pow n) (word x f) * (Fintype.card (Profile.fiber f) : ℝ) ^ u

lemma pot_nn (x : I → X → K) (u : ℝ) (a : I → Fin (n+1)) : 0 ≤ P.pot L x u a :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (P.nn ..) _

lemma charge_nn (x : I → X → K) (u : ℝ) (f : Fin n → I) : 0 ≤ P.charge L x u f :=
  mul_nonneg (P.nn ..) (by positivity)

lemma pot_charge (x : I → X → K) (hu : 0 < u) (f : Fin n → I) :
    P.pot L x u (wordType f) = P.charge L x u f ^ u⁻¹ := by
  rw [charge, Real.mul_rpow (P.nn ..) (by positivity),
    Real.rpow_rpow_inv (by positivity) hu.ne', mul_comm, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  unfold pot
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨e,hl,h⟩ := word_equiv L x g.property.symm
  unfold ρ
  rw [planeTensor_equiv e hl h]

lemma pool (x : I → X → K) (u : ℝ) (n : ℕ) :
    (∑ i, P.ρ L (x i) ^ u⁻¹) ^ n = ∑ a : I → Fin (n+1), P.pot L x u a := by
  unfold pot
  rw [Fintype.sum_fiberwise wordType (fun f => P.ρ (L.pow n) (word x f) ^ u⁻¹)]
  have h (f : Fin n → I) :
      ∏ j, P.ρ L (x (f j)) ^ u⁻¹ = P.ρ (L.pow n) (word x f) ^ u⁻¹ := by
    rw [Real.finsetProd_rpow _ _ (fun _ _ => P.nn ..)]
    exact congrArg (· ^ u⁻¹) (P.prod _ _).symm
  rw [Finset.sum_congr rfl (fun f _ => (h f).symm),
    ← Fintype.prod_sum (fun (_ : Fin n) i => P.ρ L (x i) ^ u⁻¹)]
  simp

lemma low (x : I → X → K) (hu : 0 < u)
    (h : ∀ n (f : Fin n → I), P.charge L x u f ≤ P.ρ L (∑ i, x i) ^ n) :
    ∑ i, P.ρ L (x i) ^ u⁻¹ ≤ P.ρ L (∑ i, x i) ^ u⁻¹ := by
  have hn := Real.rpow_nonneg (P.nn L (∑ i, x i)) u⁻¹
  refine Profile.le_of_slow I hn zero_le_one fun n => ?_
  rw [pool, one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun a _ => ?_
  rcases isEmpty_or_nonempty {g // wordType g = a} with he | ⟨⟨f,rfl⟩⟩
  · rw [pot,Fintype.sum_empty]
    exact pow_nonneg hn _
  · rw [pot_charge _ _ _ hu,Profile.pow_rpow_comm (P.nn ..)]
    exact Real.rpow_le_rpow (P.charge_nn ..) (h n f) (by positivity)

lemma high (x : I → X → K) (hu : 0 < u) (hw : 0 < w)
    (hp : ∀ n, P.Plus w (L.pow n))
    (h : ∀ n (f : Fin n → I),
      P.ρ (L.pow n) (row x (wordType f)) ≤ P.charge L x u f) :
    P.ρ L (∑ i, x i) ^ u⁻¹ ≤ ∑ i, P.ρ L (x i) ^ u⁻¹ := by
  have exp : u⁻¹ * (u/w) = w⁻¹ := by field_simp
  have hn : 0 ≤ ∑ i, P.ρ L (x i) ^ u⁻¹ :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (P.nn ..) _
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (P.nn ..) _) hn (div_pos hu hw),
    ← Real.rpow_mul (P.nn ..), exp]
  refine Profile.le_of_slow I (Real.rpow_nonneg hn _) zero_le_one fun n => ?_
  rw [Profile.pow_rpow_comm (P.nn ..), ← pow, expansion,
    one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine (Plus.sum hw (hp n) _).trans (Finset.sum_le_sum fun a _ => ?_)
  rcases isEmpty_or_nonempty {g // wordType g = a} with he | ⟨⟨f,rfl⟩⟩
  · rw [row,Fintype.sum_empty,P.zero,Real.zero_rpow (inv_pos.mpr hw).ne']
    positivity
  · rw [Profile.pow_rpow_comm hn, pool]
    refine (Real.rpow_le_rpow (P.nn ..) (h n f) (by positivity)).trans ?_
    rw [← exp,Real.rpow_mul (P.charge_nn ..), ← pot_charge _ _ _ hu]
    exact Real.rpow_le_rpow (P.pot_nn ..) (Finset.single_le_sum
      (fun a _ => P.pot_nn L x u a) (Finset.mem_univ (wordType f))) (by positivity)

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
