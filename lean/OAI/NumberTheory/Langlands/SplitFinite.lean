module

public import Mathlib.Data.Set.Finite.Basic
public import OAI.NumberTheory.Langlands.SplitBasic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Blockwise construction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


namespace Split

open Finset

variable {S : Split X ι} {A B : Sb X}

theorem Stable.finset_sup {u : Finset κ} {A : κ → Sb X}
    (h : ∀ i ∈ u, S.Stable (A i)) : S.Stable (u.sup A) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u _ ih =>
    rw [sup_insert]
    exact (h _ (mem_insert_self _ _)).sup (ih fun _ hj => h _ (mem_insert_of_mem hj))

theorem Stable.finset_inf {u : Finset κ} {A : κ → Sb X}
    (h : ∀ i ∈ u, S.Stable (A i)) : S.Stable (u.inf A) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u _ ih =>
    rw [inf_insert]
    exact (h _ (mem_insert_self _ _)).inf (ih fun _ hj => h _ (mem_insert_of_mem hj))

theorem Stable.part_finset (ha : S.Stable A) (u : Finset ι) :
    A ⊓ S.part u = u.sup (fun i => A ⊓ S.block i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u _ ih =>
    rw [sup_insert, coe_insert, ← Set.singleton_union, ha.part_union, ih]
    rfl

theorem Stable.sup_block [Fintype ι] (ha : S.Stable A) :
    univ.sup (fun i => A ⊓ S.block i) = A := by simp [← ha.part_finset]

theorem part_finset (S : Split X ι) (u : Finset ι) : S.part u = u.sup S.block := by
  simpa using S.stable_top.part_finset u

@[simp] theorem sup_block [Fintype ι] (S : Split X ι) : univ.sup S.block = ⊤ := by
  simp [← part_finset]

variable [Finite ι]

theorem Stable.le_of_block (ha : S.Stable A) (h : ∀ i, A ⊓ S.block i ≤ B) : A ≤ B := by
  let := Fintype.ofFinite ι
  rw [← ha.sup_block]
  exact Finset.sup_le fun i _ => h i

theorem Stable.eq_of_block (ha : S.Stable A) (hb : S.Stable B)
    (h : ∀ i, A ⊓ S.block i = B ⊓ S.block i) : A = B :=
  le_antisymm (ha.le_of_block fun i => by rw [h i]; exact inf_le_left)
    (hb.le_of_block fun i => by rw [← h i]; exact inf_le_left)

variable (S)

theorem part_le (s : Set ι) (h : ∀ i ∈ s, S.block i ≤ B) : S.part s ≤ B := by
  rw [← (Set.toFinite s).coe_toFinset, part_finset]
  exact Finset.sup_le fun i hi => h i ((Set.toFinite s).mem_toFinset.mp hi)

theorem ext_block {S T : Split X ι} (h : ∀ i, S.block i = T.block i) : S = T :=
  ext_part fun s => le_antisymm
    (S.part_le _ fun i hi => by rw [h i]; exact T.block_le_part hi)
    (T.part_le _ fun i hi => by rw [← h i]; exact S.block_le_part hi)

variable {x : El X}

theorem proj_mem_criterion (s : Set ι) (h : ∀ i ∈ s, S.proj {i} x ∈ A) : S.proj s x ∈ A := by
  classical
  induction s, Set.toFinite s using Set.Finite.induction_on with
  | empty => simp
  | @insert i s hi _ ih =>
    rw [← Set.singleton_union, S.proj_union (Set.disjoint_singleton_left.mpr hi), Mor.add_apply]
    exact A.add_mem (h i (Set.mem_insert _ _)) (ih fun _ hj => h _ (Set.mem_insert_of_mem _ hj))

theorem mem_of_proj (h : ∀ i, S.proj {i} x ∈ A) : x ∈ A := by
  simpa using S.proj_mem_criterion Set.univ (fun i _ => h i)

theorem stable_iff : S.Stable A ↔ ∀ i, (S.proj {i}).Sends A A :=
  ⟨fun h _ => h _, fun h s _ hx => S.proj_mem_criterion s fun i _ => h i hx⟩

theorem _root_.OAI.NumberTheory.Langlands.Mor.blockwise_iff_block {S : Split X ι} {T : Split Y ι} {f : Mor X Y} :
    f.Blockwise S T ↔ ∀ i, f.Sends (S.block i) (T.block i) := by
  refine ⟨fun h => h.block, fun h => Mor.blockwise_iff_part.mpr (fun s => ?_)⟩
  exact S.part_le _ (B := f.pull (T.part s)) fun i hi _ hx => T.block_le_part hi (h i hx)

private theorem isSb_mix (U : ι → Sb X) (s : Set ι) :
    IsSb (fun x => ∀ i ∈ s, S.proj {i} x ∈ U i) := by
  induction s, Set.toFinite s using Set.Finite.induction_on with
  | empty =>
    exact (⊤ : Sb X).isSb.congr fun x => ((iff_true_intro (Sb.mem_top x))).trans (by simp)
  | @insert i s _ _ ih =>
    refine (((S.proj {i}).pull (U i)).isSb_inf ⟨_, ih⟩).congr fun x => ?_
    change (S.proj {i} x ∈ U i ∧ ∀ j ∈ s, S.proj {j} x ∈ U j) ↔ _
    simp

/-- Assemble subobjects using one block of each. -/
def mix (U : ι → Sb X) : Sb X :=
  ⟨fun x => ∀ i, S.proj {i} x ∈ U i, by simpa using S.isSb_mix U Set.univ⟩

theorem mem_mix (U : ι → Sb X) : x ∈ S.mix U ↔ ∀ i, S.proj {i} x ∈ U i := .rfl

theorem stable_mix (U : ι → Sb X) : S.Stable (S.mix U) := by
  intro s x hx i
  rw [proj_proj, Set.inter_comm, ← proj_proj]
  by_cases hi : i ∈ s
  · rw [S.proj_of_block hi (S.proj_mem _ _)]
    exact hx i
  · rw [S.proj_of_block_notMem hi (S.proj_mem _ _)]
    exact (U i).zero_mem

theorem le_mix (U : ι → Sb X) (i) : U i ⊓ S.block i ≤ S.mix U := by
  rintro x ⟨hx, hb⟩ j
  by_cases h : i = j
  · subst j; rwa [S.proj_of_mem hb]
  · rw [S.proj_of_block_notMem (show i ∉ ({j} : Set ι) from h) hb]
    exact (U j).zero_mem

@[simp] theorem mix_inf_block (U : ι → Sb X) (i) :
    S.mix U ⊓ S.block i = U i ⊓ S.block i :=
  le_antisymm (fun _ h => ⟨S.proj_of_mem h.2 ▸ h.1 i, h.2⟩)
    (le_inf (S.le_mix _ _) inf_le_right)

theorem mix_le_iff (U : ι → Sb X) :
    S.mix U ≤ A ↔ ∀ i, U i ⊓ S.block i ≤ A :=
  ⟨fun h i => (S.le_mix U i).trans h, fun h =>
    (S.stable_mix U).le_of_block fun i => by rw [mix_inf_block]; exact h i⟩

theorem mix_mono : Monotone S.mix := fun _ _ h _ hx i => h i (hx i)

theorem mix_const_le (A : Sb X) : S.mix (fun _ => A) ≤ A :=
  (S.mix_le_iff _).mpr fun _ => inf_le_left

theorem Stable.mix_const {S : Split X ι} (ha : S.Stable A) :
    S.mix (fun _ => A) = A :=
  le_antisymm (S.mix_const_le A) fun _ hx _ => ha _ hx

@[simp] theorem mix_bot : S.mix (fun _ => ⊥) = ⊥ := S.stable_bot.mix_const
@[simp] theorem mix_top : S.mix (fun _ => ⊤) = ⊤ := S.stable_top.mix_const

theorem mix_inf (U V : ι → Sb X) :
    S.mix (fun i => U i ⊓ V i) = S.mix U ⊓ S.mix V := by
  ext; simp [mem_mix, forall_and]

theorem mix_sup {U V : ι → Sb X} (hu : ∀ i, S.Stable (U i)) (hv : ∀ i, S.Stable (V i)) :
    S.mix (fun i => U i ⊔ V i) = S.mix U ⊔ S.mix V := by
  refine (S.stable_mix _).eq_of_block ((S.stable_mix _).sup (S.stable_mix _)) fun i => ?_
  rw [mix_inf_block, block, (hu i).part_sup (hv i),
    (S.stable_mix _).part_sup (S.stable_mix _), ← block, mix_inf_block, mix_inf_block]

theorem map_mix [Finite κ] (f : ι → κ) {U : κ → Sb X} (h : ∀ i, S.Stable (U i)) :
    (S.map f).mix U = S.mix (U ∘ f) := by
  apply Sb.ext
  intro x
  constructor
  · intro hx i
    have hi : S.proj (f ⁻¹' {f i}) x ∈ U (f i) := hx (f i)
    have hs : ({i} : Set ι) ⊆ f ⁻¹' {f i} := Set.singleton_subset_iff.mpr rfl
    simpa only [Function.comp_apply, proj_proj, Set.inter_eq_self_of_subset_left hs]
      using h _ {i} hi
  · intro hx i
    apply S.proj_mem_criterion (f ⁻¹' {i})
    rintro j (rfl : f j = i)
    exact hx j

end Split

namespace RelA

variable [Finite ι] (S : Split X ι) (T : Split Y ι)

/-- Assemble relations using one block of each. -/
def mix (r : ι → RelA X Y) : RelA X Y :=
  ofSb ((S.prod T).mix fun i => (r i).sb)

@[simp] theorem sb_mix (r : ι → RelA X Y) :
    (mix S T r).sb = (S.prod T).mix fun i => (r i).sb := sb_ofSb _

theorem mix_rel (r : ι → RelA X Y) (x y) :
    mix S T r x y ↔ ∀ i, r i (S.proj {i} x) (T.proj {i} y) := by
  rw [← pair_mem_sb]; simp only [sb_mix, Split.mem_mix, Split.proj_prod, mem_sb, bip.map_apply,
    bip.fst_pair, bip.snd_pair]

theorem mix_blockwise (r : ι → RelA X Y) : (mix S T r).Blockwise S T := by
  rw [← stable_sb_iff, sb_mix]
  exact Split.stable_mix _ _

theorem mix_block (r : ι → RelA X Y) (i) :
    (mix S T r).onSb (S.block i) (T.block i) = (r i).onSb (S.block i) (T.block i) := by
  suffices ((mix S T r).onSb (S.block i) (T.block i)).sb =
      ((r i).onSb (S.block i) (T.block i)).sb from (sbIso _ _).injective this
  rw [sb_onSb, sb_onSb, sb_mix, ← Split.block_prod, Split.mix_inf_block]

/-- Largest blockwise subrelation. -/
def core (R : RelA X Y) : RelA X Y := mix S T fun _ => R

theorem core_le (R : RelA X Y) : R.core S T ≤ R := by
  rw [← sb_le, core, sb_mix]
  exact (S.prod T).mix_const_le _

theorem core_blockwise (R : RelA X Y) : (R.core S T).Blockwise S T := mix_blockwise S T _

theorem core_rel {R : RelA X Y} {x y} :
    R.core S T x y ↔ ∀ i, R (S.proj {i} x) (T.proj {i} y) := mix_rel ..

variable {S T} {R R' : RelA X Y}

theorem Blockwise.le_core (h : R.Blockwise S T) (h' : R ≤ R') : R ≤ R'.core S T :=
  fun _ _ hr => (core_rel _ _).mpr fun _ => h' (h _ hr)

theorem Blockwise.core_eq (h : R.Blockwise S T) : R.core S T = R :=
  le_antisymm (core_le ..) (h.le_core le_rfl)

theorem core_of_block (i) {x y} (hr : R x y) (hx : x ∈ S.block i) (hy : y ∈ T.block i) :
    R.core S T x y :=
  (R.blockwise_onSb_block S T i).le_core (onSb_le ..) ⟨hr, hx, hy⟩

theorem Blockwise.ext_block (hr : R.Blockwise S T) (hr' : R'.Blockwise S T)
    (h : ∀ i, R.onSb (S.block i) (T.block i) = R'.onSb (S.block i) (T.block i)) : R = R' := by
  suffices R.sb = R'.sb from (sbIso _ _).injective this
  refine (hr.stable_sb.eq_of_block hr'.stable_sb fun i => ?_)
  rw [Split.block_prod, ← sb_onSb, ← sb_onSb, h i]

variable {r : ι → RelA X Y} {A : ι → Sb X}

theorem mix_push (hr : ∀ i, (r i).Blockwise S T) (ha : ∀ i, S.Stable (A i)) :
    (mix S T r).push (S.mix A) = T.mix fun i => (r i).push (A i) := by
  have hm := mix_blockwise S T r
  refine (hm.stable_push (S.stable_mix A)).eq_of_block (T.stable_mix _) fun i => ?_
  rw [Split.mix_inf_block, Split.block, ← hm.part_push (S.stable_mix A),
    ← (hr i).part_push (ha i), ← Split.block, ← Split.block, mix_block,
    onSb_push, onSb_push, Split.mix_inf_block]

theorem Blockwise.push_mix (hr : R.Blockwise S T) (ha : ∀ i, S.Stable (A i)) :
    R.push (S.mix A) = T.mix fun i => R.push (A i) :=
  (congrArg (·.push (S.mix A)) hr.core_eq.symm).trans (mix_push (r := fun _ => R) (fun _ => hr) ha)

theorem mix_seq {r' : ι → RelA Y Z} {U : Split Z ι} (hr : ∀ i, (r i).Blockwise S T)
    (hr' : ∀ i, (r' i).Blockwise T U) :
    mix S T r ≫ᵣ mix T U r' = mix S U (fun i => r i ≫ᵣ r' i) := by
  have h := mix_blockwise S T r
  have h' := mix_blockwise T U r'
  refine (h.seq h').ext_block (mix_blockwise _ _ _) fun i => ?_
  rw [mix_block]
  simp only [Split.block]
  rw [h.part_seq h', (hr i).part_seq (hr' i)]
  rw [← Split.block, ← Split.block, ← Split.block, mix_block, mix_block]

theorem range_mix (hr : ∀ i, (r i).Blockwise S T) :
    (mix S T r).range = T.mix fun i => (r i).range := by
  simpa using mix_push (A := fun _ => ⊤) hr (fun _ => S.stable_top)

theorem mulVal_mix (hr : ∀ i, (r i).Blockwise S T) :
    (mix S T r).mulVal = T.mix fun i => (r i).mulVal := by
  simpa using mix_push (A := fun _ => ⊥) hr (fun _ => S.stable_bot)

@[simp] theorem flip_mix : (mix S T r).flip = mix T S fun i => (r i).flip := by
  ext; simp [mix_rel]

theorem dom_mix (hr : ∀ i, (r i).Blockwise S T) :
    (mix S T r).dom = S.mix fun i => (r i).dom := by
  rw [← range_flip, flip_mix, range_mix (fun i => (hr i).flip)]
  rfl

end RelA

namespace Mor

variable [Finite ι] {S : Split X ι} {T : Split Y ι} {f : ι → Mor X Y}
  (h : ∀ i, (f i).Blockwise S T)

/-- Assemble morphisms using one block of each. -/
def mix (h : ∀ i, (f i).Blockwise S T) : Mor X Y :=
  (RelA.mix S T fun i => (f i).asRel).toMor
    (by rw [RelA.dom_mix (fun i => (h i).asRel)]; simp)
    (by rw [RelA.mulVal_mix (fun i => (h i).asRel)]; simp)

theorem mix_asRel : (mix h).asRel = .mix S T fun i => (f i).asRel := RelA.toMor_asRel ..

theorem mix_blockwise : (mix h).Blockwise S T := by
  rw [← asRel_blockwise, mix_asRel]
  exact RelA.mix_blockwise _ _ _

theorem mix_apply (i) {x} (hx : x ∈ S.block i) : mix h x = f i x := by
  suffices ((mix h).asRel.onSb (S.block i) (T.block i)) x (f i x) from this.1
  rw [mix_asRel, RelA.mix_block]
  exact ⟨rfl, hx, (h i).block _ hx⟩

theorem _root_.OAI.NumberTheory.Langlands.Split.ext_mor_block (S : Split X ι) {f g : Mor X Y}
    (he : ∀ i, ∀ x ∈ S.block i, f x = g x) : f = g := by
  let A : Sb X := ⟨_, IsSb.eq f g⟩
  have : ⊤ ≤ A := S.stable_top.le_of_block fun i x hx => he i x hx.2
  exact Mor.ext fun x => this (Sb.mem_top x)

theorem mix_push {A} (ha : ∀ i, S.Stable (A i)) :
    (mix h).push (S.mix A) = T.mix fun i => (f i).push (A i) := by
  rw [← RelA.asRel_push, mix_asRel]
  exact RelA.mix_push (fun i => (h i).asRel) ha

end Mor
end OAI.NumberTheory.Langlands
