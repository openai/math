module

public import OAI.NumberTheory.Langlands.SplitBuild
public import OAI.NumberTheory.Langlands.Length.LengthBasic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import OAI.NumberTheory.Langlands.Defect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Prod
import OAI.NumberTheory.Langlands.Split.SplitLength
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import OAI.NumberTheory.Langlands.Layout.Align

/-!
# Independence by length
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Finset

variable {C : Ac} [Abel C] {X : C} {ι : Type*}

theorem Length.sb_finset_sup_le (ℓ : Length C ℝ) (s : Finset ι) (A : ι → Sb X) :
    ℓ.sb (s.sup A) ≤ ∑ i ∈ s, ℓ.sb (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [sup_insert, sum_insert h]
    exact (ℓ.sb_sup_le _ _).trans (add_le_add le_rfl ih)

/-- Saturation of bounds on component lengths. -/
theorem Length.sb_eq_of_big_sup [Fintype ι] (ℓ : Length C ℝ) {A : ι → Sb X} {B : ι → ℝ}
    (hle : ∀ i, ℓ.sb (A i) ≤ B i) (h : ∑ i, B i ≤ ℓ.sb (univ.sup A)) (i) :
    ℓ.sb (A i) = B i := by
  apply (hle i).eq_of_not_lt
  intro hi
  exact not_lt_of_ge (h.trans (ℓ.sb_finset_sup_le _ _))
    (sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ _, hi⟩)

theorem Split.independent_of_len [Measured C] [Fintype ι] {A : ι → Sb X}
    (ht : univ.sup A = ⊤)
    (h : ∑ i, (len C).sb (A i) ≤ len C X) : Independent A where
  total := ht
  disj {i} u hi := by
    classical
    let s := univ.erase i
    have hus : u ⊆ s := subset_erase.mpr ⟨subset_univ _, hi⟩
    apply Disjoint.mono_right (sup_mono hus)
    rw [disjoint_iff, ← (len_faithful C).sb_eq_zero]
    have hb := (len C).sb_finset_sup_le s A
    have he : insert i s = univ := insert_erase (mem_univ _)
    rw [← he, sup_insert] at ht
    rw [← he, sum_insert (by simp [s])] at h
    have hd := (len C).modular (A i) (s.sup A)
    rw [ht, Length.sb_top] at hd
    linarith [(len C).sb_nonneg (A i ⊓ s.sup A)]

namespace Length

variable {Y : ι → C} (ℓ : Length C ℝ) (f : ∀ i, Mor (Y i) X)

/-- Sum rank loss is monotone on tuples of inputs. -/
theorem finset_loss_mono {S T : ∀ i, Sb (Y i)} (h : S ≤ T) (u : Finset ι) :
    (∑ i ∈ u, ℓ.sb (S i)) - ℓ.sb (u.sup fun i => (f i).push (S i)) ≤
    (∑ i ∈ u, ℓ.sb (T i)) - ℓ.sb (u.sup fun i => (f i).push (T i)) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [sum_insert hi, sum_insert hi, sup_insert, sup_insert]
    have h1 := ℓ.modular ((f i).push (S i)) (u.sup fun j => (f j).push (S j))
    have h2 := ℓ.modular ((f i).push (T i)) (u.sup fun j => (f j).push (T j))
    have h3 := ℓ.sb_mono (inf_le_inf (h i) (le_refl (f i).ker))
    have hp j := (f j).push_mono (h j)
    have hu : (u.sup fun j => (f j).push (S j)) ≤ u.sup fun j => (f j).push (T j) :=
      Finset.sup_mono_fun fun j _ => hp j
    linarith [ℓ.sb_mono (inf_le_inf (hp i) hu), ℓ.sb_push_add (f i) (S i),
      ℓ.sb_push_add (f i) (T i)]

theorem sum_length_push [Fintype ι]
    (h : ℓ.sb (univ.sup fun i => (f i).range) = ∑ i, ℓ (Y i)) (S : ∀ i, Sb (Y i)) :
    ℓ.sb (univ.sup fun i => (f i).push (S i)) = ∑ i, ℓ.sb (S i) := by
  refine le_antisymm ((ℓ.sb_finset_sup_le _ _).trans
    (sum_le_sum fun _ _ => ℓ.sb_push_le ..)) ?_
  simpa [h] using ℓ.finset_loss_mono f (show S ≤ fun _ => ⊤ from fun _ => le_top) univ

end Length

theorem Mor.push_finset_sup {Y : C} (f : Mor X Y) (s : Finset ι) (A : ι → Sb X) :
    f.push (s.sup A) = s.sup (fun i => f.push (A i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [sup_insert, sup_insert, push_sup, ih]

end OAI.NumberTheory.Langlands

/-!
## Blocks after grouping fibers of a product
-/

namespace OAI.NumberTheory.Langlands.Split

open Finset

variable {C : Ac} [Abel C] {X : C} {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem block_map_fst (S : Split X (ι × κ)) (i : ι) :
    (S.map Prod.fst).block i = univ.sup fun j => S.block (i,j) := by
  rw [block_map]
  refine le_antisymm (S.part_le _ ?_) (Finset.sup_le fun j _ => S.block_le_part rfl)
  rintro ⟨i, j⟩ (h : i = _)
  subst_vars
  exact le_sup (f := fun j => S.block (_,j)) (mem_univ j)

theorem block_map_snd (S : Split X (ι × κ)) (j : κ) :
    (S.map Prod.snd).block j = univ.sup fun i => S.block (i,j) := by
  rw [block_map]
  refine le_antisymm (S.part_le _ ?_) (Finset.sup_le fun i _ => S.block_le_part rfl)
  rintro ⟨i, j⟩ (h : j = _)
  subst_vars
  exact le_sup (f := fun i => S.block (i,_)) (mem_univ i)

omit [Fintype κ] in
theorem len_block_map_snd (ℓ : Length C ℝ) (S : Split X (ι × κ)) (j : κ) :
    ℓ.sb ((S.map Prod.snd).block j) = ∑ i, ℓ.sb (S.block (i,j)) := by
  classical
  rw [block_map]
  have h : Prod.snd ⁻¹' {j} = (↑((univ : Finset ι) ×ˢ {j}) : Set (ι × κ)) := by
    ext ⟨x,y⟩; simp [eq_comm]
  rw [h, len_part_finset, sum_product]
  simp


omit [Fintype ι] in
theorem len_block_map_fst (ℓ : Length C ℝ) (S : Split X (ι × κ)) (i : ι) :
    ℓ.sb ((S.map Prod.fst).block i) = ∑ j, ℓ.sb (S.block (i,j)) := by
  classical
  rw [block_map]
  have h : Prod.fst ⁻¹' {i} = (↑({i} ×ˢ (univ : Finset κ)) : Set (ι × κ)) := by
    ext ⟨x,y⟩; simp [eq_comm]
  rw [h, len_part_finset, sum_product, sum_singleton]

end OAI.NumberTheory.Langlands.Split

/-!
## Alignment by block overlap
-/

namespace OAI.NumberTheory.Langlands.Split

variable {C : Ac} [Abel C] {X : C}
  {ι κ : Type*} [Fintype ι] [Finite κ]

theorem refines_of_overlap (ℓ : Length C ℝ) (S : Split X ι) (T : Split X κ)
    (f : ι → κ) {ε : ℝ}
    (h : 2 * (ℓ X - ∑ i, ℓ.sb (S.block i ⊓ T.block (f i))) ≤ ε) :
    S.layout.Refines ℓ T.layout f ε := by
  let A := S.mix fun i => T.block (f i)
  have hA : S.Stable A := S.stable_mix _
  change (S.map f).layout.Aligns ℓ T.layout ε
  refine Layout.Aligns.of_forall_block A (hA.map f) ?_ ?_
  · intro j
    suffices A ⊓ (S.map f).block j ≤ T.block j by
      exact fun x hx => ⟨x, this hx, x, rfl, rfl⟩
    rw [block_map]
    refine (hA.inf (S.stable_part _)).le_of_block fun i => ?_
    by_cases hi : f i = j
    · subst j
      apply le_trans (inf_le_inf_right _ inf_le_left)
      rw [mix_inf_block]
      exact inf_le_left
    · rw [inf_assoc, block, ← part_inter]
      have hd : (f ⁻¹' {j}) ∩ {i} = ∅ := by ext; simp; aesop
      simp [hd]
  · simpa [A, S.len_mix, inf_comm]

end OAI.NumberTheory.Langlands.Split
