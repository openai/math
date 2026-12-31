module

public import OAI.NumberTheory.Langlands.Port.Scale
public import OAI.NumberTheory.Langlands.Transverse.Finite

import OAI.NumberTheory.Langlands.Twin
import OAI.NumberTheory.Langlands.Transverse.Proof
import OAI.NumberTheory.Langlands.OfCategoryRank
import Mathlib.Tactic.LinearCombination

/-!
# MDS projection estimate

Version relative to overlapping ports, using Transverse tools.
We have both a shared spectator (doubled operator slot later) and
row-specific slots.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac
open Transverse
open bipro Port

variable {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A] {W X : A}
  {n : ℕ} {J : Type} [Fintype J]
local notation "ν" => Length.sb (len A)

/-- Each row is (θ,r)-thin against some port containing all other rows. -/
def Sparse (U : (Fin n) → Sb W) (θ r : ℝ) : Prop :=
  ∀ i, ∃ (R : A) (q : Port R W),
    (∀ j, j ≠ i → ∃ V, q.sub V = U j) ∧
    (∀ V, ν (q.sub V ⊓ U i) ≤ θ * ν (q.sub V) + r)

variable [QLinear A] (M : Matrix J (Fin n) ℚ)

private def nul (U : (Fin n) → Sb W) : Sb (copies (Fin n) W) :=
  Sb.prodPi U ⊓ (bipro.scalar W M).ker

private theorem place (q : Port X W) (U : (Fin n) → Sb X) :
    (q.array (Fin n)).sub (nul M U) = nul M (fun i => q.sub (U i)) := by
  rw [nul, nul, Port.sub_inf]
  congr 1
  · cases q
    simp only [array_bundle, sub_mk, bundle, IsoA.trans_hom, Mor.seq_push,
      AF.sub_prodPi, iso_hom, push_prodPi]
  · have e : q.rect (bipro.scalar X M) = bipro.scalar W M :=
      bipro.ext fun _ _ => by simp [map_rat_smul]
    rw [← Mor.pull_bot, array_pull, e, sub_bot, Mor.pull_bot]

private def mask (U : (Fin n) → Sb W) (t s : Finset (Fin n)) (j : (Fin n)) : Sb W :=
  if j ∈ s then (if j ∈ t then U j else ⊤) else ⊥

variable (U : (Fin n) → Sb W) (t s : Finset (Fin n))

omit [Measured A] [Tensor A] [TensorMeasured A] in
private theorem change_one (V V' : (Fin n) → Sb W) (i : (Fin n)) (hi : V i = ⊤)
    (eq : ∀ j, j ≠ i → V' j = V j) :
    nul M V' = nul M V ⊓ (proj (fun _ => W) i).pull (V' i) := by
  ext x
  simp only [nul, Sb.mem_inf, Sb.mem_prodPi, Mor.mem_pull]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨⟨fun j => ?_,k⟩,h _⟩
    by_cases e : j = i
    · simp [e,hi]
    rw [← eq j e]
    exact h j
  · rintro ⟨⟨h,k⟩,v⟩
    exact ⟨fun j => by grind,k⟩

variable {θ r : ℝ}

private def size : ℝ := ν (nul M (mask U t s))

private theorem shrink (h : Sparse U θ r) (i) (it : i ∉ t) (ins : i ∈ s) :
    size M U (insert i t) s ≤ θ * size M U t s +
      (1-θ) * size M U t (s.erase i) + r := by
  let C := nul M (mask U t s)
  let p := proj (fun _ => W) i
  have free : mask U t s i = ⊤ := by simp [mask,ins,it]
  have bound : ν (p.push C ⊓ U i) ≤ θ * ν (p.push C) + r := by
    obtain ⟨R,q,ran,b⟩ := h i
    have aux (j) : ∃ V, q.sub V = mask U t s j := by
      rw [mask]
      split
      · split
        · exact ran j (by rintro rfl; contradiction)
        · exact ⟨_,q.sub_top⟩
      · exact ⟨_,q.sub_bot⟩
    choose V hv using aux
    unfold C p
    rw [← funext hv, ← place, push_proj_array]
    exact b _
  unfold size
  rw [change_one M _ (mask U (insert i t) s) i free (fun j ne => by simp [mask,ne]),
    change_one M _ (mask U t (s.erase i)) i free (fun j ne => by simp [mask,ne]),
    show mask U (insert i t) s i = U i from by simp [mask,ins],
    show mask U t (s.erase i) i = ⊥ from by simp [mask], Mor.pull_bot,
    ← (len A).sb_push_add p (C ⊓ p.pull (U i)), Mor.push_inf_pull,
    ← (len A).sb_push_add p C]
  apply le_trans (add_le_add bound ((len A).sb_mono
    (inf_le_inf (show _ ≤ C from inf_le_left) le_rfl)))
  exact le_of_eq (by ring)

open Transverse.StepsMDS

private theorem sparse_size (h : Sparse U θ r) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    (hm : MDS M) (ts : t ⊆ s) :
    size M U t s ≤
      len A W * potential (fun _ => θ) s.card (Fintype.card J) t.card + t.card * r := by
  induction t using Finset.induction generalizing s with
  | empty =>
    simp only [Finset.card_empty, potential, drift, noiseVar, Finset.range_zero, Finset.sum_empty,
      envelope_zero, sub_zero, Nat.cast_zero, zero_mul, add_zero]
    rw [← (len A).sb_top W]
    refine mds_bound hm ((len A).toPP_mono) s (K := nul M (mask U ∅ s)) ?_ ?_
    · change _ ≤ (bipro.scalar W M).pull ⊥
      rw [Mor.pull_bot]
      exact inf_le_right
    · intro j hj
      change _ ≤ (proj _ j).pull ⊥
      exact fun x hx => Mor.mem_pull.mpr (by simpa [mask,hj] using (Sb.mem_prodPi.mp hx.1 j))
  | insert i t it ih =>
    obtain ⟨ins,sub⟩ := Finset.insert_subset_iff.mp ts
    refine (shrink M U t s h i it ins).trans ?_
    refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ih s sub) h₀)
      (mul_le_mul_of_nonneg_left (ih (s.erase i) (by grind)) (sub_nonneg.mpr h₁))) le_rfl) ?_
    rw [Finset.card_insert_of_notMem it, Finset.card_erase_of_mem ins,
      Nat.cast_sub (Finset.card_pos.mpr ⟨i,ins⟩), Nat.cast_add, Nat.cast_one]
    linear_combination mul_le_mul_of_nonneg_left
      (potential_step (t := fun _ => θ) t.card s.card (Fintype.card J)
        (fun _ => h₀) (fun _ => h₁)) ((len A).nonneg W)

variable {U}

theorem Sparse.kernel (h : Sparse U θ r) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    (hm : MDS M) (wide : θ*n ≤ Fintype.card J + (2:ℝ)) (np : 0 < n) :
    ν (Sb.prodPi U ⊓ (scalar W M).ker) ≤ (2 + √n)*len A W + n*r := by
  have hi := sparse_size M U Finset.univ Finset.univ h h₀ h₁ hm (fun _ => id)
  have eq : mask U Finset.univ Finset.univ = U := funext (fun _ => by simp [mask])
  rw [size,eq,Finset.card_univ,Fintype.card_fin] at hi
  rw [mul_comm (2 + _)]
  refine hi.trans (add_le_add (mul_le_mul_of_nonneg_left
    ((potential_final h₀ h₁ np _).trans ?_) ((len A).nonneg W)) le_rfl)
  have np' : 0 < (n:ℝ) := by exact_mod_cast np
  rw [mul_add, mul_max_of_nonneg _ _ np'.le, mul_zero, mul_sub, mul_div_cancel₀ _ np'.ne']
  refine add_le_add (max_le (by linarith only [wide]) (by norm_num))
    ((mul_le_mul_of_nonneg_left (noise_le ..) np'.le).trans ?_)
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  linarith only [np', Real.sq_sqrt np'.le]

end OAI.NumberTheory.Langlands.Law.Swap
