module

public import Mathlib.Data.Fintype.BigOperators
public import OAI.NumberTheory.HeckeWeil.AR.GapSum

/-!
# Finite direct sums

Separates reasoning with score offsets from the ambient category. In this
file we give lattice identities for direct blocks and their unions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR

/-- A finite direct decomposition of an object in a rank lattice. -/
@[ext]
structure Blocks (L : Type*) [RankLat L] (ι : Type*) [Fintype ι] where
  block : ι → L
  cover : ⨆ i, block i = ⊤
  mass : ∑ i, len (block i) = total L

namespace Blocks
variable {L : Type*} [RankLat L] {ι : Type*} [Fintype ι]
variable (b : Blocks L ι)

/-- Glue ambient cuts by restricting and adding. -/
def glue (A : ι → L) : L := ⨆ i, b.block i ⊓ A i

/-- Splitting of a cut over the blocks. -/
def Split (A : L) : Prop := b.glue (fun _ => A) = A

lemma len_iSup {A : ι → L} (h : ∀ i, A i ≤ b.block i) :
    len (⨆ i, A i) = ∑ i, len (A i) := by
  have hb : redundancy Finset.univ b.block = 0 := by
    simp [redundancy, Finset.sup_eq_iSup, b.mass, b.cover]
  have ha : redundancy Finset.univ A = 0 :=
    le_antisymm ((redundancy_mono (fun i _ => h i)).trans_eq hb) (redundancy_nonneg ..)
  symm
  simpa [redundancy, sub_eq_zero, Finset.sup_eq_iSup] using ha

lemma len_glue (A : ι → L) : len (b.glue A) = ∑ i, len (b.block i ⊓ A i) :=
  b.len_iSup (fun _ => inf_le_left)

lemma iSup_inf {A B : ι → L} (ha : ∀ i, A i ≤ b.block i) (hb : ∀ i, B i ≤ b.block i) :
    (⨆ i, A i) ⊓ (⨆ i, B i) = ⨆ i, A i ⊓ B i := by
  symm
  apply eq_of_len_eq (iSup_le (fun i => inf_le_inf (le_iSup _ i) (le_iSup _ i)))
  have hs : (⨆ i, A i) ⊔ (⨆ i, B i) = ⨆ i, A i ⊔ B i := by rw [iSup_sup_eq]
  have h := len_val (⨆ i, A i) (⨆ i, B i)
  rw [hs, b.len_iSup (fun i => sup_le (ha i) (hb i)), b.len_iSup ha, b.len_iSup hb] at h
  rw [b.len_iSup (fun i => inf_le_of_left_le (ha i))]
  apply add_right_cancel (b := ∑ i, len (A i ⊔ B i))
  rw [h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [len_val]

@[simp] lemma block_inf_glue (A : ι → L) (i : ι) :
    b.block i ⊓ b.glue A = b.block i ⊓ A i := by
  classical
  let B (j : ι) := if j = i then b.block j else ⊥
  have hj (j : ι) : B j ≤ b.block j := by dsimp [B]; split <;> simp
  have hi : B i = b.block i := ite_eq_left rfl
  have hs : (⨆ j, B j) = b.block i := by
    refine le_antisymm (iSup_le fun j => ?_) (le_trans hi.symm.le (le_iSup _ i))
    by_cases j = i <;> simp [B, *]
  unfold glue
  conv_lhs => lhs; rw [← hs]
  rw [b.iSup_inf hj (by exact fun _ => inf_le_left)]
  refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le i ?_)
  · by_cases j = i <;> simp [B, *]
  · simp [hi]

lemma glue_le_iff {A : ι → L} {X : L} :
    b.glue A ≤ X ↔ ∀ i, b.block i ⊓ A i ≤ b.block i ⊓ X := by simp [glue]

lemma glue_le {A : ι → L} {X : L} (h : ∀ i, b.block i ⊓ A i ≤ X) : b.glue A ≤ X := iSup_le h

lemma glue_le_glue {A B : ι → L} (h : ∀ i, b.block i ⊓ A i ≤ b.block i ⊓ B i) :
    b.glue A ≤ b.glue B :=
  b.glue_le_iff.mpr fun i => by simpa using h i

lemma mono_glue : Monotone b.glue := fun _ _ h => b.glue_le_glue fun i => inf_le_inf_left _ (h i)

lemma split_glue (A : ι → L) : b.Split (b.glue A) := by
  change (⨆ i, b.block i ⊓ b.glue A) = _
  simp only [block_inf_glue]; rfl

lemma split_of_le {A : L} {i : ι} (h : A ≤ b.block i) : b.Split A := by
  refine le_antisymm (b.glue_le fun _ => inf_le_right) ?_
  unfold glue
  exact le_iSup_of_le i (le_inf h le_rfl)

@[simp] lemma split_bot : b.Split ⊥ := by simp [Split, glue]
@[simp] lemma split_top : b.Split ⊤ := by simp [Split, glue, b.cover]
@[simp] lemma split_block (i : ι) : b.Split (b.block i) := b.split_of_le le_rfl

lemma glue_inf (A B : ι → L) :
    b.glue A ⊓ b.glue B = b.glue (fun i => A i ⊓ B i) := by
  unfold glue
  rw [b.iSup_inf (fun _ => inf_le_left) (fun _ => inf_le_left)]
  refine iSup_congr fun i => ?_
  dsimp; ac_rfl

namespace Split
variable {b} {X Y : L}

lemma le_iff (hx : b.Split X) : X ≤ Y ↔ ∀ i, b.block i ⊓ X ≤ b.block i ⊓ Y := by
  conv_lhs => rw [← hx]
  exact b.glue_le_iff

lemma ext (hx : b.Split X) (hy : b.Split Y) (h : ∀ i, b.block i ⊓ X = b.block i ⊓ Y) : X = Y :=
  le_antisymm (hx.le_iff.mpr fun i => (h i).le) (hy.le_iff.mpr fun i => (h i).ge)

lemma len_eq (hx : b.Split X) : len X = ∑ i, len (b.block i ⊓ X) :=
  (congrArg len hx).symm.trans (b.len_glue _)

lemma inf (hx : b.Split X) (hy : b.Split Y) : b.Split (X ⊓ Y) := by
  rw [← hx, ← hy, glue_inf]; apply split_glue

lemma sup (hx : b.Split X) (hy : b.Split Y) : b.Split (X ⊔ Y) :=
  le_antisymm (b.glue_le fun _ => inf_le_right)
    (sup_le (hx.le_iff.mpr fun i => by rw [block_inf_glue]; gcongr; exact le_sup_left)
      (hy.le_iff.mpr fun i => by rw [block_inf_glue]; gcongr; exact le_sup_right))

lemma iSup {α : Sort*} {f : α → L} (h : ∀ j, b.Split (f j)) : b.Split (⨆ j, f j) :=
  le_antisymm (b.glue_le fun _ => inf_le_right) (iSup_le fun j =>
    (h j).le_iff.mpr fun i => by rw [block_inf_glue]; exact inf_le_inf_left _ (le_iSup _ _))

lemma block_inf_iSup {α : Sort*} {f : α → L} (h : ∀ j, b.Split (f j)) (i : ι) :
    b.block i ⊓ (⨆ j, f j) = ⨆ j, b.block i ⊓ f j := by
  have hle : (⨆ j, f j) ≤ b.glue fun i => ⨆ j, b.block i ⊓ f j :=
    iSup_le fun j => (h j).le_iff.mpr fun i => by
      rw [block_inf_glue]; exact le_inf inf_le_left (le_iSup_of_le j le_rfl)
  apply le_antisymm
  · refine (inf_le_inf_left _ hle).trans ?_
    rw [block_inf_glue]; exact inf_le_right
  · exact iSup_le fun j => inf_le_inf_left _ (le_iSup _ j)

lemma block_inf_sup (hx : b.Split X) (hy : b.Split Y) (i : ι) :
    b.block i ⊓ (X ⊔ Y) = b.block i ⊓ X ⊔ b.block i ⊓ Y := by
  have h : ∀ j : Bool, b.Split (cond j X Y) := by rintro (_|_) <;> assumption
  simpa [iSup_bool_eq] using block_inf_iSup h i

lemma gap_eq (hx : b.Split X) (hy : b.Split Y) :
    gap X Y = ∑ i, gap (b.block i ⊓ X) (b.block i ⊓ Y) := by
  rw [OAI.NumberTheory.HeckeWeil.AR.gap_eq, hx.len_eq, (hx.inf hy).len_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [OAI.NumberTheory.HeckeWeil.AR.gap_eq]; ac_rfl

end Split

lemma split_iff_len (A : L) : b.Split A ↔ len A = ∑ i, len (b.block i ⊓ A) := by
  refine ⟨Split.len_eq, fun h => ?_⟩
  exact eq_of_len_eq (b.glue_le fun _ => inf_le_right) ((b.len_glue _).trans h.symm)

lemma isClosed_split : IsClosed {A | b.Split A} := by
  simp_rw [split_iff_len]
  apply isClosed_eq continuous_len
  fun_prop

/-- Union of blocks. -/
def mask (s : Set ι) : L := ⨆ i ∈ s, b.block i

lemma block_le_mask {s : Set ι} {i : ι} (h : i ∈ s) : b.block i ≤ b.mask s :=
  le_iSup₂_of_le i h le_rfl

lemma mask_eq_glue (s : Set ι) [DecidablePred (· ∈ s)] :
    b.mask s = b.glue (fun i => if i ∈ s then ⊤ else ⊥) := by
  unfold mask glue
  apply iSup_congr
  intro i
  by_cases h : i ∈ s <;> simp [h]

@[simp] lemma mask_empty : b.mask ∅ = ⊥ := by simp [mask]
@[simp] lemma mask_univ : b.mask Set.univ = ⊤ := by simp [mask, b.cover]

lemma split_mask (s : Set ι) : b.Split (b.mask s) := by classical rw [mask_eq_glue]; apply split_glue

lemma block_inf_mask (s : Set ι) (i : ι) [Decidable (i ∈ s)] :
    b.block i ⊓ b.mask s = if i ∈ s then b.block i else ⊥ := by
  classical
  rw [mask_eq_glue, block_inf_glue]
  by_cases i ∈ s <;> simp [*]

@[simp] lemma mask_singleton (i : ι) : b.mask {i} = b.block i := by simp [mask]

lemma mono_mask : Monotone b.mask := fun _ _ h => iSup₂_le fun _ hi => b.block_le_mask (h hi)

lemma mask_union (s t : Set ι) : b.mask (s ∪ t) = b.mask s ⊔ b.mask t :=
  le_antisymm
    (iSup₂_le fun _ h => h.elim (fun hs => le_sup_of_le_left (b.block_le_mask hs))
      (fun ht => le_sup_of_le_right (b.block_le_mask ht)))
    (sup_le (b.mono_mask Set.subset_union_left) (b.mono_mask Set.subset_union_right))

lemma mask_inter (s t : Set ι) : b.mask (s ∩ t) = b.mask s ⊓ b.mask t := by
  classical
  simp_rw [b.mask_eq_glue, glue_inf]
  congr; funext i
  by_cases i ∈ s <;> by_cases i ∈ t <;> simp [*]

lemma len_mask (s : Set ι) [DecidablePred (· ∈ s)] :
    len (b.mask s) = ∑ i, if i ∈ s then len (b.block i) else 0 := by
  rw [(b.split_mask _).len_eq]
  simp [block_inf_mask, apply_ite len]

lemma mask_inf_split {A : L} (h : b.Split A) (s : Set ι) :
    b.mask s ⊓ A = ⨆ i ∈ s, b.block i ⊓ A := by
  classical
  rw [mask_eq_glue, ← h, glue_inf, h]
  unfold glue
  exact iSup_congr fun i => by by_cases i ∈ s <;> simp [*]

variable {κ : Type*} [Fintype κ]

/-- Collapse along a map of indices. -/
@[simps] def coarsen (p : ι → κ) : Blocks L κ where
  block k := b.mask {i | p i = k}
  cover := top_unique (b.cover.ge.trans (iSup_le fun i =>
    le_iSup_of_le (p i) (b.block_le_mask (show p i = p i from rfl))))
  mass := by
    classical
    simp_rw [len_mask]
    rw [Finset.sum_comm]
    simpa using b.mass

lemma Split.coarsen {b : Blocks L ι} {A : L} (h : b.Split A) (p : ι → κ) :
    (b.coarsen p).Split A := by
  refine le_antisymm ((b.coarsen p).glue_le fun _ => inf_le_right) ?_
  refine h.ge.trans (b.glue_le fun i => ?_)
  unfold glue
  exact le_iSup_of_le (p i) (inf_le_inf_right _ (b.block_le_mask (show p i = p i from rfl)))

lemma mask_coarsen (p : ι → κ) (s : Set κ) :
    (b.coarsen p).mask s = b.mask (p ⁻¹' s) := by
  apply le_antisymm
  · refine iSup₂_le fun k hk => b.mono_mask ?_
    rintro i (hi : p i = k)
    show p i ∈ s
    exact hi.symm ▸ hk
  · refine iSup₂_le fun i hi => le_trans ?_ ((b.coarsen p).block_le_mask hi)
    exact b.block_le_mask (show p i = p i from rfl)

/-- Common refinement. -/
@[simps] def joint (c : Blocks L κ) (h : ∀ j, b.Split (c.block j)) : Blocks L (ι × κ) where
  block ij := b.block ij.1 ⊓ c.block ij.2
  cover := top_unique (c.cover.ge.trans (iSup_le fun j => (h j).ge.trans
    (b.glue_le fun i => le_iSup_of_le (i,j) le_rfl)))
  mass := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← c.mass]
    exact Finset.sum_congr rfl fun j _ => (h j).len_eq.symm

lemma split_comm (c : Blocks L κ) (h : ∀ j, b.Split (c.block j)) (i : ι) :
    c.Split (b.block i) := by
  rw [Split, glue]
  simpa [c.cover, inf_comm] using (Split.block_inf_iSup h i).symm

lemma split_joint {c : Blocks L κ} {A : L} (h : ∀ j, b.Split (c.block j))
    (hb : b.Split A) (hc : c.Split A) : (b.joint c h).Split A := by
  refine le_antisymm ((b.joint c h).glue_le fun _ => inf_le_right) ?_
  refine hc.ge.trans (c.glue_le fun j => ?_)
  refine ((h j).inf hb).ge.trans (b.glue_le fun i => ?_)
  unfold glue
  exact le_iSup_of_le (i,j) (inf_assoc ..).ge

section Grade
variable [LinearOrder ι]

/-- Grade according to increasing index (small indices are subobjects). -/
def grade (A : L) : L := b.glue fun i => b.mask (Set.Iio i) ⊔ A

lemma split_grade (A : L) : b.Split (b.grade A) := b.split_glue _

lemma block_inf_grade (i : ι) (A : L) :
    b.block i ⊓ b.grade A = b.block i ⊓ (b.mask (Set.Iio i) ⊔ A) :=
  b.block_inf_glue _ _

lemma mono_grade : Monotone b.grade :=
  fun _ _ h => b.mono_glue fun _ => sup_le_sup_left h _

lemma Split.grade {b : Blocks L ι} {A : L} (h : b.Split A) : b.grade A = A := by
  apply (b.split_grade A).ext h
  intro i
  rw [block_inf_grade, (b.split_mask _).block_inf_sup h, block_inf_mask]
  simp

lemma sum_prefix_diff (f : Set ι → ℝ) :
    ∑ i, (f (Set.Iic i) - f (Set.Iio i)) = f Set.univ - f ∅ := by
  suffices ∀ (s : Finset ι), IsLowerSet (s : Set ι) →
      ∑ i ∈ s, (f (Set.Iic i) - f (Set.Iio i)) = f s - f ∅ by
    simpa using this Finset.univ (by simp [IsLowerSet])
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    intro h
    have hic : Set.Iic a = (insert a s : Finset ι) := by
      apply Set.Subset.antisymm
      · exact fun _ hi => h hi (Finset.mem_insert_self ..)
      · rintro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact le_rfl
        · exact (hlt i hi).le
    have hio : Set.Iio a = (s : Set ι) := by
      apply Set.Subset.antisymm
      · rintro i (hi : i < a)
        exact (Finset.mem_insert.mp (hic.le hi.le)).resolve_left hi.ne
      · exact fun i hi => hlt i hi
    rw [Finset.sum_insert (fun ha => (hlt a ha).false), ih (by rw [← hio]; exact isLowerSet_Iio _),
      hic, hio]
    ring


lemma mask_Iic (i : ι) : b.mask (Set.Iic i) = b.block i ⊔ b.mask (Set.Iio i) := by
  rw [← b.mask_singleton i, ← b.mask_union]
  congr
  ext
  simp [le_iff_eq_or_lt]

lemma len_grade (A : L) : len (b.grade A) = len A := by
  have h (i : ι) :
      len (b.block i ⊓ (b.mask (Set.Iio i) ⊔ A)) =
        len (b.block i) - (len (b.mask (Set.Iic i) ⊔ A) - len (b.mask (Set.Iio i) ⊔ A)) := by
    rw [mask_Iic, sup_assoc]
    linarith [len_val (b.block i) (b.mask (Set.Iio i) ⊔ A)]
  rw [grade, len_glue]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, b.mass, sum_prefix_diff (fun s => len (b.mask s ⊔ A))]
  simp

lemma gap_grade (A B : L) : gap (b.grade A) (b.grade B) ≤ gap A B := by
  rw [gap_eq, gap_eq, len_grade, ← b.len_grade (A ⊓ B)]
  exact sub_le_sub_left (len_mono (le_inf (b.mono_grade inf_le_left) (b.mono_grade inf_le_right))) _
end Grade
end Blocks
end OAI.NumberTheory.ShaFiniteness
