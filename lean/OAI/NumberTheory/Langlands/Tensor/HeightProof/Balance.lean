module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Dyadic
public import OAI.NumberTheory.Langlands.Tensor.Gates.Bounded
import OAI.NumberTheory.Langlands.Tensor.HeightProof.Signs

/-! 
# Balanced contraction

A cheap gate applied to large input dimension could suffer large
archimedean amplification. We decompose into cheap gates for which
a given small vector stays small. Loss scales only with output dimension.
 -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical

open Modular

variable {X K α β : Type} [Field K]
  {A : Format X α} {B : Format X β}

section

private def signed (g : Gates A B K) (f : ∀ x, A.Key x → ℤ) : Gates A B K where
  val x b a := (f x (A.key x a) : K) * g x b a
  respects _ _ _ _ _ h k := by rw [g.respects h k,(A.key_eq ..).mpr k]

variable [Fintype X] {g : Gates A B K}

private theorem signed_coeff (f : ∀ x, A.Key x → ℤ) (b a) :
    (signed g f).coeff b a = ↑(∏ x, f x (A.key x a)) * g.coeff b a := by
  simp [Gates.coeff,finprod_eq_prod_of_fintype,signed,Finset.prod_mul_distrib]

omit [Fintype X] in
private theorem signed_bounded (hg : g.Bounded 0) {f : ∀ x, A.Key x → ℤ}
    (hf : ∀ x k, |f x k| ≤ 1) :
    (signed g f).Bounded 0 := by
  intro x b a
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hf x (A.key x a))
  change Bits ((f x _ : K) * _) 0
  interval_cases f x (A.key x a) <;> push_cast <;> simp
  · exact (hg x b a).neg
  · exact .zero
  · exact hg x b a

variable [NumberField K] [Fintype α] [Fintype β]
  {S : Stage K} {t : α → K} {c l : ℝ}

private theorem energy (hg : g.Bounded 0) (hc : c ≤ 0) (ht : Cost S .inf t c)
    (hl : 0 ≤ l) (fit : Fits (β × (K →+* ℂ)) l) :
    ∑ a, ∑ i : β × (K →+* ℂ), ‖i.2 (g.coeff i.1 a * t a)‖^2 ≤ ((2:ℝ)^(c+l))^2 := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i : β × (K →+* ℂ), ((2:ℝ)^c)^2 := by
      refine Finset.sum_le_sum fun i _ => le_trans ?_ (ht.energy hc i.2)
      refine Finset.sum_le_sum fun a _ => ?_
      rw [map_mul,norm_mul]
      have hle : ‖i.2 (g.coeff i.1 a)‖ ≤ 1 := by simpa using (hg.coeff i.1 a).arch i.2
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (by positivity) hle) _
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        add_comm,Real.rpow_add (by norm_num),mul_pow]
      exact mul_le_mul_of_nonneg_right ((fits_iff.mp fit).trans
        (le_self_pow₀ (Real.one_le_rpow (by norm_num) hl) (by decide))) (by positivity)

/-- Balanced decomposition of a gate. -/
private theorem balance' (hg : g.Bounded 0) (hc : c ≤ 0) (ht : Cost S .inf t c)
    (hl : 0 ≤ l) (fit : Fits (β × (K →+* ℂ)) l)
    (d : ℕ) (hd : Fintype.card α < 2 ^ d) :
    ∃ (ι : Type) (_ : Fintype ι) (h : ι → Gates A B K) (z : ι → K),
      Fintype.card ι = d ^ Fintype.card X ∧
      (∀ i, (h i).Bounded 0) ∧
      (∀ i b, Arch ((h i).apply t b) (c+l)) ∧
      ∀ u, g.apply u = ∑ i, z i • (h i).apply u := by
  let v (a) (j : β × (K →+* ℂ)) := j.2 (g.coeff j.1 a * t a)
  obtain ⟨ι,_,z,f,card,hf,hb,eq⟩ := balanced_signs A d hd v
  let s (i a) := ∏ x, f i x (A.key x a)
  refine ⟨ι,inferInstance,fun i => signed g (f i),fun i => z i,
    card,fun i => signed_bounded hg (hf i),?_,?_⟩
  · intro i b σ
    apply le_of_sq_le_sq _ (by positivity)
    have e : σ ((signed g (f i)).apply t b) = ∑ a, s i a • v a (b,σ) := by
      simp only [Gates.apply,finsum_eq_sum_of_fintype,signed_coeff,mul_assoc,
        map_sum,map_mul,map_intCast,v,s,zsmul_eq_mul]
    rw [e]
    exact (Finset.single_le_sum
      (f := fun j => ‖∑ a, s i a • v a j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)).trans
        ((hb i).trans (energy hg hc ht hl fit))
  · intro u
    funext b
    simp only [Gates.apply,finsum_eq_sum_of_fintype,signed_coeff,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    have e : ∑ i, (z i : K) * ↑(s i a) = 1 := by exact_mod_cast eq a
    unfold s at e
    simp only [← mul_assoc, ← Finset.sum_mul,e,one_mul]

end

variable [NumberField K] [Finite X] [Finite α] [Finite β]
  {S : Stage K} {t : α → K} {c l r d : ℝ} {g : Gates A B K}

theorem balance (hg : g.Bounded 0) (hc : c ≤ 0) (ht : Cost S .inf t c)
    (hl : 0 ≤ l) (fit : Fits (β × (K →+* ℂ)) l)
    (hr : 0 ≤ r) (hf : Fits α r)
    (hd : (r+1) ^ Nat.card X ≤ (2:ℝ)^d) :
    ∃ (ι : Type) (_ : Fintype ι) (h : ι → Gates A B K) (z : ι → K),
      Fits ι d ∧
      (∀ i, (h i).Bounded 0) ∧
      (∀ i b, Arch ((h i).apply t b) (c+l)) ∧
      ∀ u, g.apply u = ∑ i, z i • (h i).apply u := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let n := ⌊r⌋₊ + 1
  have hn : r < n := by simpa [n] using Nat.lt_floor_add_one r
  have hcard : Fintype.card α < 2 ^ n := by
    have k := (fits_iff.mp hf).trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hn)
    rw [Real.rpow_natCast] at k
    exact_mod_cast k
  obtain ⟨ι,_,h,z,card,k⟩ := balance' hg hc ht hl fit n hcard
  refine ⟨ι,inferInstance,h,z,?_,k⟩
  rw [fits_iff,card,Nat.cast_pow,← Nat.card_eq_fintype_card]
  exact le_trans (pow_le_pow_left₀ (by positivity)
    (show (n:ℝ) ≤ r+1 by simpa [n] using Nat.floor_le hr) _) hd

omit [Finite β] in
theorem denom_gate (hg : g.Bounded 0) (hc : c ≤ 0) (ht : Cost S .fin t c) (b) :
    Denom (g.apply t b) (c+1) :=
  Denom.finsum (fun a => by simpa using (hg.coeff b a).denom.mul (ht.denom hc a))

end OAI.NumberTheory.Langlands.Tensor.HeightProof
