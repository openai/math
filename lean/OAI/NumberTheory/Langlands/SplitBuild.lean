module

public import OAI.NumberTheory.Langlands.SplitFinite
public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.Sb.Project

/-!
# Constructing decompositions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


namespace Split

open Finset
open scoped Classical

section Orth

variable [Fintype ι] (e : ι → Mor X X)

/-- Orthogonal partition of unity. -/
structure Ortho : Prop where
  idem (i) : e i ≫ₐ e i = e i
  zero {i j} : i ≠ j → e i ≫ₐ e j = 0
  total : ∑ i, e i = aid X

omit [Abel C] in
theorem Ortho.seq_sum {e : ι → Mor X X} (h : Ortho e) (i) (u : Finset ι) :
    e i ≫ₐ ∑ j ∈ u, e j = if i ∈ u then e i else 0 := by
  rw [Mor.seq_sum]
  split
  · next hi =>
      rw [sum_eq_single_of_mem i hi (fun j _ hj => h.zero hj.symm), h.idem]
  · next hi =>
      exact sum_eq_zero fun j hj => h.zero (ne_of_mem_of_not_mem hj hi).symm

/-- Construct a split from orthogonal projectors summing to the identity. -/
def ofOrtho (h : Ortho e) : Split X ι where
  proj s := ∑ i ∈ s.toFinset, e i
  proj_univ := by simpa using h.total
  proj_empty := by simp
  proj_seq s t := by
    rw [Mor.sum_seq]
    simp only [h.seq_sum, ← sum_filter]
    congr
    ext
    simp
  proj_add_compl s := by
    rw [← sum_union (by simp [disjoint_compl_right])]
    simpa using h.total

omit [Abel C] in
@[simp] theorem ofOrtho_proj_singleton (h : Ortho e) (i) :
    (ofOrtho e h).proj {i} = e i := by simp [ofOrtho]

@[simp] theorem block_ofOrtho (h : Ortho e) (i) :
    (ofOrtho e h).block i = (e i).range := by simp [block, part]

end Orth

omit [Abel C] in
theorem proj_finset (S : Split X ι) (u : Finset ι) :
    S.proj u = ∑ i ∈ u, S.proj {i} := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [sum_insert hi, coe_insert, ← Set.singleton_union,
      S.proj_union (Set.disjoint_singleton_left.mpr hi), ih]

omit [Abel C] in
theorem ortho [Fintype ι] (S : Split X ι) : Ortho (fun i => S.proj {i}) where
  idem i := by simp [proj_seq]
  zero h := by simp [proj_seq, h]
  total := by simp [← S.proj_finset]

section Independent

variable [Fintype ι] (A : ι → Sb X)

/-- Conditions for prescribing blocks. -/
structure Independent : Prop where
  disj {i} (u : Finset ι) : i ∉ u → Disjoint (A i) (u.sup A)
  total : univ.sup A = ⊤

variable {A}

namespace Independent

variable (h : Independent A)

private theorem compl (h : Independent A) (i) :
    IsCompl (A i) ((univ.erase i).sup A) := by
  refine ⟨h.disj _ (notMem_erase _ _), ?_⟩
  rw [codisjoint_iff, ← sup_insert, insert_erase (mem_univ _), h.total]

private def p (h : Independent A) (i : ι) : Mor X X := (A i).project _ (h.compl i)

private theorem range_p (i) : (h.p i).range = A i := Sb.range_project _

private theorem orth : Ortho h.p := by
  have hid (i) : h.p i ≫ₐ h.p i = h.p i := Sb.project_seq _
  have hne {i j} (hn : i ≠ j) : h.p i ≫ₐ h.p j = 0 := by
    suffices (h.p i).range ≤ (h.p j).ker from Mor.range_le_ker_iff.mp this
    rw [h.range_p, p, Sb.ker_project]
    exact le_sup (mem_erase.mpr ⟨hn, mem_univ _⟩)
  refine ⟨hid, hne, ?_⟩
  let f := ∑ i, h.p i
  let S : Sb X := ⟨_, IsSb.eq f (aid X)⟩
  suffices ⊤ ≤ S from Mor.ext fun x => this (Sb.mem_top x)
  rw [← h.total]
  refine Finset.sup_le (fun i _ => ?_)
  rw [← h.range_p]
  have hh : h.p i ≫ₐ f = h.p i := by
    unfold f; rw [Mor.seq_sum, sum_eq_single_of_mem i (mem_univ i)
      (fun j _ hj => hne hj.symm), hid]
  rintro _ ⟨x, rfl⟩
  change f _ = aid X _
  rw [← Mor.seq_apply, hh, Mor.aid_apply]

end Independent

/-- Construct a split with prescribed blocks. -/
@[no_expose] def ofIndependent (A : ι → Sb X) (h : Independent A) : Split X ι :=
  ofOrtho h.p h.orth

@[simp] theorem block_ofIndependent (h : Independent A) (i) :
    (ofIndependent A h).block i = A i :=
  (block_ofOrtho h.p h.orth i).trans (h.range_p i)

theorem independent (S : Split X ι) : Independent S.block where
  disj u hi := by rw [← part_finset]; exact S.disjoint_part (Set.disjoint_singleton_left.mpr hi)
  total := S.sup_block

end Independent

section Pull

variable (T : Split Y ι) {f : Mor X Y}

/-- Restriction along a monomorphism onto a stable subobject. -/
def pull (hf : f.Monic) (ht : T.Stable f.range) : Split X ι where
  proj s := hf.lift (f ≫ₐ T.proj s) (by
    rintro _ ⟨x, rfl⟩
    rw [Mor.seq_apply]
    exact ht s ⟨_, rfl⟩)
  proj_univ := hf.cancel.mp (by simp)
  proj_empty := hf.cancel.mp (by simp)
  proj_seq s t := hf.cancel.mp (by
    rw [Mor.seq_assoc, hf.lift_seq, hf.lift_seq, ← Mor.seq_assoc,
      hf.lift_seq, Mor.seq_assoc, T.proj_seq])
  proj_add_compl s := hf.cancel.mp (by simp [Mor.add_seq, ← Mor.seq_add])

theorem pull_blockwise (hf : f.Monic) (ht : T.Stable f.range) :
    f.Blockwise (T.pull hf ht) T := fun _ => hf.lift_seq ..

theorem _root_.OAI.NumberTheory.Langlands.Mor.Blockwise.part_monic {S : Split X ι} {T : Split Y ι}
    (h : f.Blockwise S T) (hf : f.Monic) (s : Set ι) :
    f.pull (T.part s) = S.part s := by
  ext
  rw [Mor.mem_pull, mem_part, mem_part, ← h.apply]
  exact ⟨fun he => hf he, fun he => congrArg _ he⟩

@[simp] theorem part_pull (hf : f.Monic) (ht : T.Stable f.range) (s : Set ι) :
    (T.pull hf ht).part s = f.pull (T.part s) :=
  ((T.pull_blockwise hf ht).part_monic hf _).symm

end Pull

section Push

variable (S : Split X ι) {f : Mor X Y}

/-- Quotient along an epimorphism with stable kernel. -/
def push (hf : f.Epic) (hs : S.Stable f.ker) : Split Y ι where
  proj s := hf.desc (S.proj s ≫ₐ f) (by
    intro x hx
    rw [Mor.mem_ker, Mor.seq_apply]
    exact hs s hx)
  proj_univ := hf.cancel.mp (by simp)
  proj_empty := hf.cancel.mp (by simp)
  proj_seq s t := hf.cancel.mp (by
    rw [← Mor.seq_assoc, hf.seq_desc, Mor.seq_assoc, hf.seq_desc,
      hf.seq_desc, ← Mor.seq_assoc, S.proj_seq])
  proj_add_compl s := hf.cancel.mp (by simp [Mor.seq_add, ← Mor.add_seq])

theorem push_blockwise (hf : f.Epic) (hs : S.Stable f.ker) :
    f.Blockwise S (S.push hf hs) := fun _ => (hf.seq_desc ..).symm

theorem _root_.OAI.NumberTheory.Langlands.Mor.Blockwise.part_epic {S : Split X ι} {T : Split Y ι}
    (h : f.Blockwise S T) (hf : f.Epic) (s : Set ι) :
    f.push (S.part s) = T.part s := by
  simpa [hf.range] using (h.part_push S.stable_top s).symm

@[simp] theorem part_push (hf : f.Epic) (hs : S.Stable f.ker) (s : Set ι) :
    (S.push hf hs).part s = f.push (S.part s) :=
  ((S.push_blockwise hf hs).part_epic hf _).symm

end Push

namespace Stable

variable {S : Split X ι} {A : Sb X}

/-- Restriction. -/
def sub (h : S.Stable A) : Split A.obj ι := S.pull A.incl_monic (by simpa)

/-- Quotient. -/
def quot (h : S.Stable A) : Split A.quot ι := S.push A.proj_epic (by simpa)

theorem incl (h : S.Stable A) : A.incl.Blockwise h.sub S := S.pull_blockwise _ _

theorem proj (h : S.Stable A) : A.proj.Blockwise S h.quot := S.push_blockwise _ _

end Stable

section Single

/-- Concentrate in one block. -/
def single (X : C) (i : ι) : Split X ι where
  proj s := if i ∈ s then aid X else 0
  proj_univ := by simp
  proj_empty := by simp
  proj_seq s t := by by_cases h : i ∈ s <;> simp [h]
  proj_add_compl s := by by_cases h : i ∈ s <;> simp [h]

omit [Abel C] in
theorem proj_single (i : ι) (s : Set ι) :
    (single X i).proj s = if i ∈ s then aid X else 0 := rfl

theorem part_single (i : ι) (s : Set ι) :
    (single X i).part s = if i ∈ s then ⊤ else ⊥ := by
  rw [part, proj_single]
  split <;> simp

omit [Abel C] in
@[simp] theorem map_single (i : ι) (f : ι → κ) :
    (single X i).map f = single X (f i) := rfl

omit [Abel C] in
@[simp] theorem map_const (S : Split X ι) (i : κ) : S.map (fun _ => i) = single X i := by
  refine ext fun s => ?_
  rw [proj_map, proj_single]
  by_cases h : i ∈ s <;> simp [Set.preimage, h]

@[simp] theorem _root_.OAI.NumberTheory.Langlands.RelA.blockwise_single (R : RelA X Y) (i : ι) :
    R.Blockwise (single X i) (single Y i) := by
  intro s x y hr
  by_cases h : i ∈ s <;> simp [proj_single, h, hr]

/-- Empty decomposition on the zero object. -/
def zero (C : Ac) (ι : Type*) : Split (0 : C) ι where
  proj _ := 0
  proj_univ := (Mor.aid_zero C).symm
  proj_empty := rfl
  proj_seq _ _ := by simp
  proj_add_compl _ := by simp [Mor.aid_zero]

end Single

section Mix

variable [Finite ι]

/-- Combine compatible further decompositions, choosing one on each block. -/
def mixSplit (S : Split X ι) (T : ι → Split X κ)
    (h : ∀ i s, ((T i).proj s).Blockwise S S) : Split X κ where
  proj s := Mor.mix (f := fun i => (T i).proj s) (fun i => h i s)
  proj_univ := S.ext_mor_block fun i x hx => by rw [Mor.mix_apply _ i hx, proj_univ]
  proj_empty := S.ext_mor_block fun i x hx => by rw [Mor.mix_apply _ i hx, proj_empty]
  proj_seq s t := S.ext_mor_block fun i x hx => by
    rw [Mor.seq_apply, Mor.mix_apply _ i hx, Mor.mix_apply _ i ((h i s).block i hx),
      Mor.mix_apply _ i hx, ← Mor.seq_apply, proj_seq]
  proj_add_compl s := S.ext_mor_block fun i x hx => by
    rw [Mor.add_apply, Mor.mix_apply _ i hx, Mor.mix_apply _ i hx,
      proj_add_compl_apply, Mor.aid_apply]

theorem part_mixSplit (S : Split X ι) (T : ι → Split X κ)
    (h : ∀ i s, ((T i).proj s).Blockwise S S) (s : Set κ) :
    (S.mixSplit T h).part s = S.mix fun i => (T i).part s := by
  simpa [mixSplit, part] using
    Mor.mix_push (f := fun i => (T i).proj s) (fun i => h i s)
      (A := fun _ => ⊤) (fun _ => S.stable_top)

/-- Common refinement of commuting splits. -/
def cross (S : Split X ι) (T : Split X κ) (h : ∀ s, (T.proj s).Blockwise S S) :
    Split X (ι × κ) :=
  S.mixSplit (fun i => T.map (i, ·)) (fun _ _ => h _)

variable (S : Split X ι) (T : Split X κ) (h : ∀ s, (T.proj s).Blockwise S S)

@[simp] theorem cross_map_snd : (S.cross T h).map Prod.snd = T := by
  refine ext_part fun s => ?_
  erw [part_map, cross, part_mixSplit]
  exact ((h s).asRel.range).mix_const

@[simp] theorem cross_map_fst : (S.cross T h).map Prod.fst = S := by
  refine ext fun s => S.ext_mor_block fun i x hx => ?_
  simp only [proj_map, cross, mixSplit]
  rw [Mor.mix_apply _ i hx]
  by_cases hi : i ∈ s
  · rw [S.proj_of_block hi hx]; simp [Set.preimage, hi]
  · rw [S.proj_of_block_notMem hi hx]; simp [Set.preimage, hi]

omit [Finite ι] in
theorem block_prod_idx (U : Split X (ι × κ)) (i j) :
    U.block (i, j) = (U.map Prod.fst).block i ⊓ (U.map Prod.snd).block j := by
  rw [block_map, block_map, ← part_inter, block]
  congr
  ext ⟨_, _⟩
  simp

@[simp] theorem block_cross (i j) : (S.cross T h).block (i, j) = S.block i ⊓ T.block j := by
  simp [block_prod_idx]

end Mix

end Split
end OAI.NumberTheory.Langlands
