module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Mixer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CrossPacking
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EnergyPack

/-!
# Packing in cell-cross notation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Oxide

variable (s : Oxide L)


lemma cross_star (F G) : s.cross (star F) (star G) = conj (s.cross F G) := by
  simp [cross,needle,bump_both_star,lapPair,twist_star,mean_star,
    map_ofNat, apply_ite (starRingEnd ℂ), Complex.conj_tsum]

lemma cross_add_left (F G H) : s.cross (F + G) H = s.cross F H + s.cross G H := by
  rw [← s.cross_swap, s.cross_add,map_add,s.cross_swap,s.cross_swap]

lemma cross_smul_left (z : ℂ) (F G) : s.cross (z • F) G = conj z * s.cross F G := by
  rw [← s.cross_swap, s.cross_smul,map_mul,s.cross_swap]

lemma cross_scale (a b : ℝ) (F G) :
    (s.cross (a • F) (b • G)).re = a * b * (s.cross F G).re := by
  rw [← Complex.coe_smul a, ← Complex.coe_smul b, s.cross_smul_left,s.cross_smul]
  simp [mul_assoc]

variable {ι : Type*} [Fintype ι] {c : ι → ℝ} {B : ℝ≥0}

lemma carton {F : ι → Score L} (hc : ∀ i, 0 ≤ c i) (hf : ∀ i, Sunny (F i))
    (hb : ∀ i, s.price (F i) ≤ B) (hd : ∀ i j, i ≠ j → Apart (F i) (F j)) :
    CrossPacked c B (fun i j => (s.cross (F i) (F j)).re) := by
  let G i := c i • F i
  let p i := c i ^2 * (B:ℝ)
  let K i j := (s.cross (G i) (G j)).re
  let E' (T : Finset ι) := s.price (∑ i ∈ T, G i)
  have gs i : Sunny (G i) := (hf i).smul (hc i)
  have gd i j (h : i ≠ j) : Apart (G i) (G j) := by
    intro x
    change (↑(c i) * F i x) * (↑(c j) * F j x) = 0
    rw [mul_mul_mul_comm, hd i j h x, mul_zero]
  have key : -(∑ i, (2 * p i - K i i)) ≤ ∑ i, ∑ j, K i j := by
    apply energy_pack E'
    · intro i j; unfold K; rw [← s.cross_swap]; rfl
    · simp [E']
    · intro i
      unfold E' G p
      let b : ℝ≥0 := ⟨c i,hc i⟩
      rw [Finset.sum_singleton,s.price_smul (hf i) (hc i)]
      change (ENNReal.ofReal b ^ 2 * s.price (F i) : ℝ≥0∞) ≤ (((b:ℝ)^2 * B : ℝ) : EReal)
      rw [← NNReal.coe_pow, ← NNReal.coe_mul,
        ← EReal.coe_nnreal_eq_coe_real, ENNReal.coe_mul, ENNReal.coe_pow,
        ENNReal.ofReal_coe_nnreal]
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (by gcongr; exact hb i)
    · intro T i hi
      unfold E' K
      rw [Finset.sum_insert hi, Finset.sum_singleton, ← Complex.re_sum, ← s.cross_sum]
      have hd' : Apart (G i) (∑ j ∈ T, G j) := by
        intro x; rw [coe_sum,Finset.sum_apply,Finset.mul_sum]
        exact Finset.sum_eq_zero fun j hj => gd i j (ne_of_mem_of_not_mem hj hi).symm x
      simpa using s.mix .zero (gs i) (.sum fun j _ => gs j) hd'
  simp only [K,G,p,s.cross_scale] at key
  unfold CrossPacked
  rw [← neg_le_iff_add_nonneg]
  apply le_trans _ key
  exact le_of_eq (congrArg Neg.neg (Finset.sum_congr rfl fun i _ => by ring))

lemma carton_spin (F G : ι → Score L) {B : ℝ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → (let H i := F i + (z • G i + star (z • G i));
      CrossPacked c B (fun i j => (s.cross (H i) (H j)).re))) :
    CrossPacked c B (fun i j => (s.cross (F i) (F j)).re + 2 * (s.cross (G i) (G j)).re) := by
  let U z i := (z:ℂ) • G i + star ((z:ℂ) • G i)
  have k (z) (hz : ‖z‖ = 1) : CrossPacked c B
      (fun i j => (s.cross (F i) (F j)).re + (s.cross (U z i) (U z j)).re) := by
    apply (h z hz).mid (h (-z) (by rwa [norm_neg]))
    have eu i : -z • G i + star (-z • G i) = (-1 : ℂ) • U z i := by simp [U]
    intro i j
    dsimp only
    rw [eu,eu]
    change _ = (s.cross (F i + U z i) (F j + U z j)).re + _
    simp only [cross_add,cross_add_left,cross_smul,cross_smul_left,map_neg,map_one,
      neg_one_mul,Complex.add_re,Complex.neg_re]
    ring
  apply (k 1 (by simp)).mid (k Complex.I (by simp))
  intro i j
  simp only [U,star_smul,cross_add,cross_add_left,cross_smul,cross_smul_left,cross_star]
  simp
  ring

end Oxide

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
