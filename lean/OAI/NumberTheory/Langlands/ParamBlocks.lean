module

public import OAI.NumberTheory.Langlands.Param.BlockDefs
public import OAI.NumberTheory.Langlands.Param.Sp
public import OAI.NumberTheory.Langlands.TimeBridge

/-!
# Sp blocks of a parameter (time and SU2)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {W : Type*} [Group W] [TopologicalSpace W]
  (P Q : Param (W × SU2))

@[simp] theorem unitary_sp (A : Param W) (h : ℕ) : (A.sp h).Unitary ↔ A.Unitary := by
  constructor
  · intro ha
    have := ha.comp (.inl ..)
    rw [comp_sp_inl, unitary_nsmul] at this
    exact this.resolve_left (Nat.succ_ne_zero _)
  · exact fun ha => ha.box (unitary_of_compact _)

theorem unitary_iff_multSp :
    P.Unitary ↔ ∀ h, (P.multSp h).Unitary := by
  constructor
  · intro hp h
    exact (unitary_sp ..).mp (hp.of_le (P.sp_multSp_le h))
  · intro hu
    rw [← P.sum_sp_multSp]
    exact (unitary_sum ..).mpr (fun h _ => (unitary_sp ..).mpr (hu h))

theorem unitary_iff_comp_inl :
    P.Unitary ↔ (P.comp (.inl ..)).Unitary := by
  induction P using sp_induction with
  | zero => simp
  | add X Y hx hy => simp [hx, hy]
  | sp =>
    rw [unitary_sp, comp_sp_inl, unitary_nsmul, or_iff_right (Nat.succ_ne_zero _)]

variable [HasTime W] (σ : UDual W) (x : ℝ) (h : ℕ)

@[simp] theorem simple_block : (block σ x h).Simple := by simp [block]

@[simp] theorem unitary_block : (block σ x h).Unitary ↔ x = 0 := by simp [block]

@[simp] theorem block_inj (τ : UDual W) (y : ℝ) (j : ℕ) :
    block σ x h = block τ y j ↔ σ = τ ∧ x = y ∧ h = j := by
  rw [block, block, sp_inj _ _ (simple_timeBlock _ _).ne_zero, timeBlock_inj, and_assoc]

theorem block_zero : block σ 0 h = σ.toParam.sp h := by simp [block]

theorem twist_block (y : ℝ) : (block σ x h).twist y = block σ (x + y) h := by
  rw [block, twist_sp, twist_timeBlock, block]

@[simp] theorem dual_block [ContinuousInv W] :
    (block σ x h).dual = block σ.dual (-x) h := by simp [block]

theorem Simple.exists_block {P : Param (W × SU2)} (hp : P.Simple) :
    ∃ σ x h, P = block σ x h := by
  obtain ⟨A, h, ha, rfl⟩ := hp.exists_sp
  obtain ⟨⟨σ, x⟩, -, rfl⟩ := timeLabelling.surj ha
  exact ⟨σ, x, h, rfl⟩

theorem blockLabelling :
    Labelling (fun b : UDual W × ℝ × ℕ => block b.1 b.2.1 b.2.2) (fun _ => True) where
  simple _ := simple_block ..
  inj := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩; simp
  surj hp := by obtain ⟨_, _, _, rfl⟩ := hp.exists_block; exact ⟨(_, _, _), trivial, rfl⟩

@[elab_as_elim]
theorem block_induction {motive : Param (W × SU2) → Prop} (P : Param (W × SU2))
    (zero : motive 0) (block : ∀ σ x h, motive (Param.block σ x h))
    (add : ∀ A B, motive A → motive B → motive (A + B)) : motive P :=
  blockLabelling.induction P zero (fun _ _ => block ..) add

@[simp] theorem blocks_zero : (0 : Param (W × SU2)).blocks = 0 := blockLabelling.decode_zero

@[simp] theorem blocks_add : (P + Q).blocks = P.blocks + Q.blocks :=
  blockLabelling.decode_add P Q

/-- The additive map for `blocks`. -/
def blocksHom : Param (W × SU2) →+ Multiset (UDual W × ℝ × ℕ) where
  toFun x := x.blocks
  map_zero' := blocks_zero ..
  map_add' _ _ := blocks_add ..

@[simp] theorem blocksHom_apply (x : Param (W × SU2)) : blocksHom x = x.blocks := rfl

@[simp] theorem blocks_sum {ι : Type*} (s : Finset ι) (p : ι → Param (W × SU2)) :
    (∑ i ∈ s, p i).blocks = ∑ i ∈ s, (p i).blocks :=
  map_sum blocksHom p s

@[simp] theorem blocks_multiset_sum (s : Multiset (Param (W × SU2))) :
    s.sum.blocks = (s.map (·.blocks)).sum :=
  map_multiset_sum blocksHom s

@[simp] theorem blocks_nsmul (n : ℕ) (x : Param (W × SU2)) :
    (n • x).blocks = n • x.blocks :=
  map_nsmul blocksHom n x

theorem blocks_le_iff : P.blocks ≤ Q.blocks ↔ P ≤ Q :=
  blockLabelling.decode_le_iff P Q

theorem blocks_injective : Function.Injective (fun P : Param (W × SU2) => P.blocks) :=
  blockLabelling.decode_injective

theorem map_blocks :
    P.blocks.map (fun b => block b.1 b.2.1 b.2.2) = P.factors :=
  blockLabelling.map_decode P

@[simp] theorem sum_blocks :
    (P.blocks.map (fun b => block b.1 b.2.1 b.2.2)).sum = P :=
  blockLabelling.sum_decode P

theorem blocks_eq {m : Multiset (UDual W × ℝ × ℕ)}
    (h : (m.map (fun b => block b.1 b.2.1 b.2.2)).sum = P) : P.blocks = m :=
  blockLabelling.decode_eq P (fun _ _ => trivial) h

theorem mem_blocks {b : (UDual W × ℝ × ℕ)} :
    b ∈ P.blocks ↔ block b.1 b.2.1 b.2.2 ≤ P :=
  (blockLabelling.mem_decode P).trans (and_iff_right trivial)

theorem count_blocks [DecidableEq (UDual W × ℝ × ℕ)] (b : (UDual W × ℝ × ℕ)) :
    P.blocks.count b = (block b.1 b.2.1 b.2.2).mult P :=
  blockLabelling.count_decode P trivial

@[simp] theorem blocks_block : (block σ x h).blocks = {(σ, x, h)} :=
  blockLabelling.decode_block (i := (σ, x, h)) trivial

theorem unitary_iff_blocks :
    P.Unitary ↔ ∀ b ∈ P.blocks, b.2.1 = 0 := by
  rw [unitary_iff_factors, ← map_blocks]
  constructor
  · exact fun hu b hb => (unitary_block ..).mp (hu _ (Multiset.mem_map.mpr ⟨b, hb, rfl⟩))
  · intro hu A hA
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hA
    exact (unitary_block ..).mpr (hu b hb)

theorem blocks_sp (A : Param W) :
    (A.sp h).blocks = A.timeBlocks.map fun b => (b.1, b.2, h) := by
  induction A using time_induction with
  | zero => simp
  | add => simp [*]
  | block => rw [← block, blocks_block, timeBlocks_timeBlock, Multiset.map_singleton]

@[simp] theorem blocks_one : (1 : Param (W × SU2)).blocks = {(1, 0, 0)} := by
  rw [← one_sp_zero, blocks_sp]
  simp

theorem blocks_twist (y : ℝ) :
    (P.twist y).blocks = P.blocks.map fun b => (b.1, b.2.1 + y, b.2.2) := by
  induction P using block_induction <;> simp [twist_block, *]

theorem blocks_dual [ContinuousInv W] :
    P.dual.blocks = P.blocks.map fun b => (b.1.dual, -b.2.1, b.2.2) := by
  induction P using block_induction <;> simp [*]

theorem spFactors_eq_map_blocks :
    P.spFactors = P.blocks.map fun b => (timeBlock b.1 b.2.1, b.2.2) := by
  induction P using block_induction with
  | zero => simp
  | add => simp [*]
  | block =>
    rw [blocks_block, block, (simple_timeBlock _ _).spFactors_sp, Multiset.map_singleton]

@[simp] theorem multSp_block (j : ℕ) :
    (block σ x h).multSp j = if h = j then timeBlock σ x else 0 :=
  multSp_sp ..

theorem timeBlocks_multSp :
    (P.multSp h).timeBlocks =
      (P.blocks.filter (fun b => b.2.2 = h)).map fun b => (b.1, b.2.1) := by
  induction P using block_induction with
  | zero => simp
  | add => simp [*]
  | block τ y j =>
    by_cases e : j = h <;> simp [Multiset.filter_singleton, e]

end OAI.NumberTheory.Langlands.Param

namespace OAI.NumberTheory.Langlands.UDual

variable {W : Type*} [Group W] [TopologicalSpace W] (σ : UDual W) (h : ℕ)

/-- Special unitary simple. -/
def sp : UDual (W × SU2) :=
  (σ.toParam.sp h).irrep (by simp) (by simp)

@[simp] theorem toParam_sp : (σ.sp h).toParam = σ.toParam.sp h := Param.toParam_irrep ..

@[simp] theorem sp_inj {τ : UDual W} {j : ℕ} :
    σ.sp h = τ.sp j ↔ σ = τ ∧ h = j := by
  rw [← toParam_inj, toParam_sp, toParam_sp, Param.sp_inj _ _ σ.simple_toParam.ne_zero,
    toParam_inj]

theorem exists_sp (σ : UDual (W × SU2)) : ∃ τ j, σ = sp τ j := by
  obtain ⟨A, j, ha, e⟩ := σ.simple_toParam.exists_sp
  have hu : A.Unitary := (Param.unitary_sp A j).mp (e ▸ σ.unitary_toParam)
  exact ⟨A.irrep hu ha, j, toParam_injective (by simpa using e)⟩

end OAI.NumberTheory.Langlands.UDual

namespace OAI.NumberTheory.Langlands.Param

variable {W : Type*} [Group W] [TopologicalSpace W] [HasTime W]
  (P : Param (W × SU2)) (σ : UDual W) (x : ℝ) (h : ℕ)

theorem timeBlock_sp : timeBlock (σ.sp h) x = block σ x h := by
  rw [timeBlock, UDual.toParam_sp, twist_sp]
  rfl

@[simp] theorem timeBlocks_block : (block σ x h).timeBlocks = {(σ.sp h, x)} := by
  rw [← timeBlock_sp, timeBlocks_timeBlock]

theorem timeBlocks_eq_map_blocks :
    P.timeBlocks = P.blocks.map fun b => (b.1.sp b.2.2, b.2.1) := by
  induction P using block_induction <;> simp [*]

end OAI.NumberTheory.Langlands.Param
