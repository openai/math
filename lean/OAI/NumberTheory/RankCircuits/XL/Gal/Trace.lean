module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Gauge
public import OAI.NumberTheory.RankCircuits.XL.North.Seal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

variable {p : Nat.Primes} {ι : Type}

open Polynomial in
lemma integral_family [Finite ι] {x : ι → QL p} (h : ∀ i, ‖x i‖ ≤ 1) :
    IsIntegral ℤ_[p] x := by
  cases nonempty_fintype ι
  have hroot (i) : ∃ f : ℤ_[p][X], f.Monic ∧ aeval (x i) f = 0 :=
    (North.integral_iff ..).mpr (h i)
  choose f hf hr using hroot
  refine ⟨∏ i, f i, monic_prod_of_monic _ _ (fun i _ => hf i), ?_⟩
  change aeval x _ = 0
  funext i
  change (Pi.evalAlgHom ℤ_[p] _ i) (aeval x _) = 0
  rw [← aeval_algHom_apply, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hr i)

open Polynomial in
-- Reverse-polynomial argument as in mathlib's fact integral extensions reflect units.
lemma mem_of_integral_inv {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {S : Subalgebra R A} {x y : A} (hx : x ∈ S) (hm : x * y = 1) (hi : IsIntegral R y) :
    y ∈ S := by
  obtain ⟨f, mf, hy⟩ := hi
  let : Invertible y := ⟨x,hm,by rw [mul_comm, hm]⟩
  have hz : aeval x f.reverse = 0 :=
    (eval₂_reverse_eq_zero_iff _ y f).mpr hy
  rw [← X_mul_divX_add f.reverse, coeff_zero_reverse, mf.leadingCoeff,
      map_add, map_mul, aeval_X, map_one, map_one] at hz
  have hxy := congrArg (· * y) hz
  rw [add_mul, mul_right_comm, hm, one_mul, one_mul, zero_mul, ← neg_eq_iff_add_eq_zero] at hxy
  rw [← hxy]
  apply neg_mem
  rw [show x = S.val ⟨x,hx⟩ from rfl, aeval_algHom_apply]
  exact Subtype.coe_prop _

lemma inv_mem_sample [Finite ι] {R : Subalgebra ℤ_[p] (ι → QL p)} {x : ι → QL p}
    (hx : x ∈ R) (hu : ∀ i, ‖x i‖ = 1) :
    (fun i => (x i)⁻¹) ∈ R := by
  apply mem_of_integral_inv hx
  · exact funext fun i => mul_inv_cancel₀ (norm_ne_zero_iff.mp ((hu i).trans_ne one_ne_zero))
  · exact integral_family fun i => by simp [hu]

lemma residue_two (hp : 3 ≤ (p : ℕ)) : (2 : ZMod p) ≠ 0 := by
  simpa using mt (CharP.cast_eq_zero_iff (ZMod p) p 2).mp
    (Nat.not_dvd_of_pos_of_lt (by decide) hp)

lemma mem_half [Finite ι] (hp : 3 ≤ (p : ℕ)) (R : Subalgebra ℤ_[p] (ι → QL p)) :
    (fun _ => (2 : QL p)⁻¹) ∈ R := by
  have h : (fun _ => (2 : QL p)) ∈ R := by simpa only [map_ofNat] using sample_ink R 2
  have hred : Reduces (2 : QL p) (2 : ZMod p) := by simpa using Reduces.natCast (p := p) 2
  exact inv_mem_sample h fun _ => hred.norm_eq (residue_two hp)

namespace Packet

variable {a : Anchor p}

lemma entry00 (V : Packet a) (g : GQ) :
    V.rho g 0 0 = (V.tr g + V.tr (conjInf * g)) * 2⁻¹ := by
  simp only [Lifting.tr, map_mul, sigma, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  simp
  ring

lemma entry11 (V : Packet a) (g : GQ) :
    V.rho g 1 1 = V.tr g - V.rho g 0 0 := by
  simp [Lifting.tr, Matrix.trace_fin_two]

lemma entry_cross (V : Packet a) (g h : GQ) :
    V.rho g 0 1 * V.rho h 1 0 = V.rho (g*h) 0 0 - V.rho g 0 0 * V.rho h 0 0 := by
  simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two]

lemma entry10 (V : Packet a) (g : GQ) :
    V.rho g 1 0 = V.rho (a.h*g) 0 0 - V.rho a.h 0 0 * V.rho g 0 0 := by
  rw [← entry_cross, upper, one_mul]

lemma entry01 (V : Packet a) (g : GQ) :
    V.rho g 0 1 = (V.rho (g*a.h) 0 0 - V.rho g 0 0 * V.rho a.h 0 0) * (V.rho a.h 1 0)⁻¹ := by
  rw [← entry_cross, mul_assoc, mul_inv_cancel₀ V.lower, mul_one]

theorem ext_tr {V W : Packet a} (h : ∀ g, V.tr g = W.tr g) : V = W := by
  have h00 (g) : V.rho g 0 0 = W.rho g 0 0 := by rw [entry00, entry00, h, h]
  have h10 (g) : V.rho g 1 0 = W.rho g 1 0 := by rw [entry10, entry10, h00, h00, h00]
  apply ext
  intro g
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00 _
  · change V.rho g 0 1 = W.rho g 0 1
    rw [entry01, entry01, h00, h00, h00, h10]
  · exact h10 _
  · change V.rho g 1 1 = W.rho g 1 1
    rw [entry11, entry11, h, h00]

/-- Trace generation of matrix entries on finite samples. -/
theorem trace_gen [Finite ι] (z : ι → Packet a)
    {R : Subalgebra ℤ_[p] (ι → QL p)} (ht : ∀ g, (fun i => (z i).tr g) ∈ R) :
    EntriesIn R (fun i => (z i).toLifting) := by
  have h00 (g) : (fun i => (z i).rho g 0 0) ∈ R := by
    simp only [entry00]
    exact R.mul_mem (R.add_mem (ht g) (ht (conjInf*g))) (mem_half a.three_le R)
  have h10 (g) : (fun i => (z i).rho g 1 0) ∈ R := by
    simp only [entry10]
    exact R.sub_mem (h00 (a.h*g)) (R.mul_mem (h00 a.h) (h00 g))
  have hu : (fun i => ((z i).rho a.h 1 0)⁻¹) ∈ R :=
    inv_mem_sample (h10 a.h) fun i => ((z i).reduction _ _ _).norm_eq a.lower
  intro g i j
  fin_cases i <;> fin_cases j
  · exact h00 _
  · change (fun i => (z i).rho g 0 1) ∈ R
    simp only [entry01]
    exact R.mul_mem (R.sub_mem (h00 (g*a.h)) (R.mul_mem (h00 g) (h00 a.h))) hu
  · exact h10 _
  · change (fun i => (z i).rho g 1 1) ∈ R
    simp only [entry11]
    exact R.sub_mem (ht g) (h00 g)

end Packet

end OAI.NumberTheory.RankCircuits.XL.Gal
