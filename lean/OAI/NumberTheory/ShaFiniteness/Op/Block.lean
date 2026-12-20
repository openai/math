module

public import OAI.NumberTheory.ShaFiniteness.Op.Rat
public import OAI.NumberTheory.ShaFiniteness.Op.Port

/-!
# Masks on spectator blocks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Op

open OAI.NumberTheory.RankCircuits NSA Pas Classical

variable {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
  {ι : Type} (b : S ⟶ᵢ fixed ι)

@[internal] def blocks (s : Set ι) : Op S K G := mask ★(fun x => b x ∈ s)

@[internal] def block (i : ι) : Op S K G := mask ★(fun x => b x = i)

lemma blocks_singleton (i : ι) : blocks b {i} = (block b i : Op S K G) := by
  standardize
  rfl

@[simp] lemma blocks_univ : blocks b Set.univ = (1 : Op S K G) := by
  rw [← mask_true, blocks]
  congr 1; standardize; rfl

@[simp] lemma blocks_empty : blocks b ∅ = (0 : Op S K G) := by
  rw [← mask_false, blocks]
  congr 1; standardize; rfl

lemma blocks_mul (s t : Set ι) :
    blocks b s * blocks b t = (blocks b (s ∩ t) : Op S K G) := by
  rw [blocks, blocks, mask_mul, blocks]
  congr 1
  standardize; rfl

lemma blocks_mul_block (s : Set ι) (i : ι) [Decidable (i ∈ s)] :
    blocks b s * block b i = (if i ∈ s then block b i else 0 : Op S K G) := by
  rw [← blocks_singleton, blocks_mul]
  split_ifs with h
  · rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr h)]
  · rw [Set.inter_singleton_of_notMem h, blocks_empty]

lemma block_mul_blocks (i : ι) (s : Set ι) [Decidable (i ∈ s)] :
    block b i * blocks b s = (if i ∈ s then block b i else 0 : Op S K G) := by
  rw [← blocks_mul_block]
  exact (mask_commute ..).eq

lemma block_mul [DecidableEq ι] (i j : ι) :
    block b i * block b j = (if i = j then block b i else 0 : Op S K G) := by
  rw [← blocks_singleton b j, block_mul_blocks]
  simp

@[simp] lemma block_idem (i : ι) :
    block b i * block b i = (block b i : Op S K G) := mask_idem _

lemma blocks_union {s t : Set ι} (h : Disjoint s t) :
    blocks b (s ∪ t) = (blocks b s + blocks b t : Op S K G) := by
  standardize
  rw [Matrix.diagonal_add]
  congr 1
  funext x
  by_cases hx : b x ∈ s
  · simp [hx, Set.disjoint_left.mp h hx]
  simp [hx]

lemma finset_sum_block (s : Finset ι) :
    ∑ i ∈ s, block b i = (blocks b ↑s : Op S K G) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, ih, Finset.coe_insert, ← Set.singleton_union,
        blocks_union _ (by simpa), blocks_singleton]

lemma sum_block [Fintype ι] : ∑ i, block b i = (1 : Op S K G) := by
  rw [finset_sum_block, Finset.coe_univ, blocks_univ]

variable (i : ι)

lemma coeff_block_mul (A : Op S K G) (x y : S) (g : Hy G) :
    (block b i * A).coeff x y g = if b x = std i then A.coeff x y g else 0 := by
  rw [block, coeff_mask_mul]
  split_ifs <;> try rfl
  all_goals rename_i h k; standardize with h k; contradiction

lemma coeff_mul_block (A : Op S K G) (x y : S) (g : Hy G) :
    (A * block b i).coeff x y g = if b y = std i then A.coeff x y g else 0 := by
  rw [block, coeff_mul_mask]
  split_ifs <;> try rfl
  all_goals rename_i h k; standardize with h k; contradiction

@[simp] lemma pure_block : (block b i : Op S K G).Pure := pure_mask _

@[simp] lemma good_block [NumberField K] (n : ℕˢ) :
    (block b i : Op S K G).Good n := good_mask _

@[simp] lemma cost_block [NumberField K] (n : ℕˢ) :
    (block b i : Op S K G).cost n = 0 := cost_mask ..

@[simp] lemma rat_block [NumberField K] (n : ℕˢ) :
    (block b i : Op S K G).Rat n := rat_mask _

variable (s : Set ι)

lemma coeff_blocks_mul (A : Op S K G) (x y : S) (g : Hy G) :
    (blocks b s * A).coeff x y g = if ★(b x ∈ s) then A.coeff x y g else 0 := by
  rw [blocks, coeff_mask_mul]
  split_ifs <;> try rfl
  all_goals rename_i h k; standardize with h k; contradiction

lemma coeff_mul_blocks (A : Op S K G) (x y : S) (g : Hy G) :
    (A * blocks b s).coeff x y g = if ★(b y ∈ s) then A.coeff x y g else 0 := by
  rw [blocks, coeff_mul_mask]
  split_ifs <;> try rfl
  all_goals rename_i h k; standardize with h k; contradiction

@[simp] lemma pure_blocks : (blocks b s : Op S K G).Pure := pure_mask _

@[simp] lemma good_blocks [NumberField K] (n : ℕˢ) :
    (blocks b s : Op S K G).Good n := good_mask _

@[simp] lemma cost_blocks [NumberField K] (n : ℕˢ) :
    (blocks b s : Op S K G).cost n = 0 := cost_mask ..

@[simp] lemma rat_blocks [NumberField K] (n : ℕˢ) :
    (blocks b s : Op S K G).Rat n := rat_mask _

lemma commute_block (A : Op S K G) (h : ∀ x y g, A.coeff x y g ≠ 0 → b x = b y) :
    Commute A (block b i) := by
  apply ext
  intro x y g
  rw [coeff_block_mul, coeff_mul_block]
  by_cases hz : A.coeff x y g = 0
  · simp [hz]
  rw [h _ _ _ hz]

lemma block_commute {ι' : Type} (b' : S ⟶ᵢ fixed ι') (i' : ι') :
    Commute (block b i) (block b' i' : Op S K G) := mask_commute ..

lemma block_zero (j : ι) (A : Op S K G)
    (h : ∀ x y g, b x = std i → b y = std j → A.coeff x y g = 0) :
    block b i * A * block b j = 0 := by
  apply ext; intro x y g
  rw [coeff_mul_block, coeff_block_mul, coeff_zero]
  split_ifs with hy hx
  · exact h _ _ _ hx hy
  · rfl
  · rfl

variable {T : Obj.{0}} [HIdx T] (p : HP T S)

lemma inflate_block :
    inflate p (block b i) = (block (icomp b (hpGet p)) i : Op T K G) := by
  rw [block, inflate_mask, block]
  congr 1; standardize; rfl

lemma inflate_blocks :
    inflate p (blocks b s) = (blocks (icomp b (hpGet p)) s : Op T K G) := by
  rw [blocks, inflate_mask, blocks]
  congr 1; standardize; rfl

end OAI.NumberTheory.ShaFiniteness.Op
