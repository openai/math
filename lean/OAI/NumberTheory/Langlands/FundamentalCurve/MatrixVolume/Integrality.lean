module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.VolumeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Projection

/-! Integrality closure. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


private lemma falling_integral {t : ℝ} (h : ∀ k, 0 ≤ falling t k) :
    ∃ k : ℕ, t = k := by
  by_contra! hn
  have hp (k : ℕ) : 0 < falling t k :=
    lt_of_le_of_ne (h k) (Finset.prod_ne_zero_iff.mpr
      (fun i _ => sub_ne_zero.mpr (hn i))).symm
  obtain ⟨k,hk⟩ := exists_nat_gt t
  have hh := hp (k+1)
  rw [falling_succ] at hh
  exact (mul_neg_of_pos_of_neg (hp k) (sub_neg.mpr hk)).not_gt hh

lemma Laws.integralTrace (L : Laws A a V) : IntegralTrace A a := by
  intro p hp hs hm
  apply falling_integral
  intro k
  have hd : Herm A (0 : Sq n Empty) := Herm.zero
  have h := (L.range (hd.stack hp hs k 1)).1
  rw [L.stack_volume hd PSD.zero hp hs hm k 1 one_pos, L.empty, one_pow, one_mul, mul_one] at h
  exact h

theorem integralityTheorem : IntegralityTheorem :=
  ⟨fun L => L.integralTrace⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
