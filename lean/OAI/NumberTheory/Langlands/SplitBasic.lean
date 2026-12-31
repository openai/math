module

public import OAI.NumberTheory.Langlands.LayoutSplit
public import OAI.NumberTheory.Langlands.RelA.RelABasic

/-!
# Algebra of decompositions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


namespace Split

variable (S : Split X ι) {x : El X} {s t : Set ι}

theorem proj_proj (s t : Set ι) (x : El X) :
    S.proj s (S.proj t x) = S.proj (s ∩ t) x := by rw [← Mor.seq_apply, proj_seq, Set.inter_comm]

@[simp] theorem proj_proj_self (s : Set ι) (x : El X) :
    S.proj s (S.proj s x) = S.proj s x := by simp [proj_proj]

@[simp] theorem proj_add_compl_apply (s : Set ι) (x : El X) :
    S.proj s x + S.proj sᶜ x = x := by rw [← Mor.add_apply, proj_add_compl, Mor.aid_apply]

theorem mem_part : x ∈ S.part s ↔ S.proj s x = x := by
  constructor
  · rintro ⟨_, rfl⟩; simp
  · exact fun h => ⟨_, h⟩

@[simp] theorem proj_mem (s : Set ι) (x : El X) : S.proj s x ∈ S.part s := ⟨x, rfl⟩

theorem proj_of_mem (h : x ∈ S.part s) : S.proj s x = x := (S.mem_part).mp h

theorem part_mono : Monotone S.part := by
  rintro s t h x ⟨y, rfl⟩
  rw [mem_part, proj_proj, Set.inter_eq_self_of_subset_right h]

theorem block_le_part {i} (hi : i ∈ s) : S.block i ≤ S.part s :=
  S.part_mono (Set.singleton_subset_iff.mpr hi)

@[simp] theorem proj_eq_zero : S.proj s x = 0 ↔ x ∈ S.part sᶜ := by
  rw [mem_part]
  constructor
  · intro h
    simpa [h] using S.proj_add_compl_apply s x
  · intro h
    rw [← h, proj_proj]
    simp

@[simp] theorem ker_proj (s : Set ι) : (S.proj s).ker = S.part sᶜ := by ext; simp

theorem proj_of_block {i} (hi : i ∈ s) (h : x ∈ S.block i) : S.proj s x = x :=
  S.proj_of_mem (S.block_le_part hi h)

theorem proj_of_block_notMem {i} (hi : i ∉ s) (h : x ∈ S.block i) : S.proj s x = 0 :=
  S.proj_eq_zero.mpr (S.block_le_part hi h)

@[simp] theorem part_empty : S.part ∅ = ⊥ := by simp [part]
@[simp] theorem part_univ : S.part Set.univ = ⊤ := by simp [part]

@[simp] theorem part_inter (s t : Set ι) : S.part (s ∩ t) = S.part s ⊓ S.part t := by
  apply le_antisymm (le_inf (S.part_mono Set.inter_subset_left)
    (S.part_mono Set.inter_subset_right))
  rintro x ⟨hs, ht⟩
  rw [mem_part, ← proj_proj, S.proj_of_mem ht, S.proj_of_mem hs]

theorem stable_part (s : Set ι) : S.Stable (S.part s) := by
  rintro t x ⟨y, rfl⟩
  rw [proj_proj]
  exact S.part_mono Set.inter_subset_right (S.proj_mem _ _)

theorem stable_block (i) : S.Stable (S.block i) := S.stable_part _

@[simp] theorem part_union (s t : Set ι) : S.part (s ∪ t) = S.part s ⊔ S.part t := by
  refine le_antisymm ?_ (sup_le (S.part_mono Set.subset_union_left)
    (S.part_mono Set.subset_union_right))
  intro x hx
  refine ⟨_, S.proj_mem _ _, _, ?_, S.proj_add_compl_apply s x⟩
  have h : sᶜ ∩ (s ∪ t) ⊆ t := fun _ hi => hi.2.resolve_left hi.1
  exact S.part_mono h (by rw [part_inter]; exact ⟨S.proj_mem _ _, S.stable_part _ _ hx⟩)

omit [Abel C] in
theorem proj_union (h : Disjoint s t) : S.proj (s ∪ t) = S.proj s + S.proj t := by
  rw [← Mor.seq_aid (S.proj (s ∪ t)), ← S.proj_add_compl s, Mor.seq_add,
    proj_seq, proj_seq, Set.union_inter_distrib_right, Set.union_inter_distrib_right]
  simp [Set.disjoint_iff_inter_eq_empty.mp h.symm,
    Set.inter_eq_self_of_subset_left (show t ⊆ sᶜ from fun _ ht hs => Set.disjoint_left.mp h hs ht)]

theorem disjoint_part (h : Disjoint s t) : Disjoint (S.part s) (S.part t) := by
  rw [disjoint_iff, ← part_inter, Set.disjoint_iff_inter_eq_empty.mp h, part_empty]

theorem compl_part (s : Set ι) : IsCompl (S.part s) (S.part sᶜ) := by
  constructor
  · exact S.disjoint_part disjoint_compl_right
  · rw [codisjoint_iff, ← part_union]
    simp

theorem ext_part {S S' : Split X ι} (h : ∀ s, S.part s = S'.part s) : S = S' := by
  refine ext fun s => Mor.ext fun x => ?_
  have hs : S'.proj s x ∈ S.part s := by rw [h]; exact S'.proj_mem _ _
  have ht : S'.proj sᶜ x ∈ S.part sᶜ := by rw [h]; exact S'.proj_mem _ _
  calc
    _ = S.proj s (S'.proj s x + S'.proj sᶜ x) := by rw [proj_add_compl_apply]
    _ = S'.proj s x := by
      rw [Mor.map_add, S.proj_of_mem hs, S.proj_eq_zero.mpr ht, add_zero]

@[simp] theorem part_map (f : ι → κ) (s : Set κ) : (S.map f).part s = S.part (f ⁻¹' s) := rfl

theorem block_map (f : ι → κ) (i) : (S.map f).block i = S.part (f ⁻¹' {i}) := rfl

theorem stable_of_le_block (A : Sb X) {i} (h : A ≤ S.block i) : S.Stable A := by
  intro s x hx
  by_cases hi : i ∈ s
  · rwa [S.proj_of_block hi (h hx)]
  · rw [S.proj_of_block_notMem hi (h hx)]
    exact A.zero_mem

@[simp] theorem stable_top : S.Stable ⊤ := fun _ _ _ => trivial

@[simp] theorem stable_bot : S.Stable ⊥ := by simp [Stable]

variable {S} {A B : Sb X}

theorem Stable.inf (ha : S.Stable A) (hb : S.Stable B) : S.Stable (A ⊓ B) :=
  fun s _ h => ⟨ha s h.1, hb s h.2⟩

theorem Stable.sup (ha : S.Stable A) (hb : S.Stable B) : S.Stable (A ⊔ B) := by
  rintro s _ ⟨_, h, _, h', rfl⟩
  exact ⟨_, ha _ h, _, hb _ h', (Mor.map_add ..).symm⟩

theorem Stable.push (ha : S.Stable A) (s : Set ι) :
    (S.proj s).push A = A ⊓ S.part s :=
  le_antisymm
    (by rintro _ ⟨_, h, rfl⟩; exact ⟨ha _ h, S.proj_mem _ _⟩)
    (fun _ h => ⟨_, h.1, S.proj_of_mem h.2⟩)

theorem Stable.pull (ha : S.Stable A) (s : Set ι) :
    (S.proj s).pull A = A ⊔ S.part sᶜ := by
  apply le_antisymm
  · exact fun x h => ⟨_, h, _, S.proj_mem _ _, S.proj_add_compl_apply _ x⟩
  · rw [← ker_proj]
    exact sup_le (ha s) ((S.proj s).ker_le_pull A)

theorem Stable.part_sup (ha : S.Stable A) (hb : S.Stable B) (s : Set ι) :
    (A ⊔ B) ⊓ S.part s = (A ⊓ S.part s) ⊔ (B ⊓ S.part s) := by
  rw [← (ha.sup hb).push, ← ha.push, ← hb.push, Mor.push_sup]

theorem Stable.part_add_compl (ha : S.Stable A) (s : Set ι) :
    (A ⊓ S.part s) ⊔ (A ⊓ S.part sᶜ) = A :=
  le_antisymm (sup_le inf_le_left inf_le_left)
    fun x h => ⟨_, ⟨ha _ h, S.proj_mem _ _⟩, _, ⟨ha _ h, S.proj_mem _ _⟩,
      S.proj_add_compl_apply _ x⟩

theorem Stable.part_union (ha : S.Stable A) (s t : Set ι) :
    A ⊓ S.part (s ∪ t) = (A ⊓ S.part s) ⊔ (A ⊓ S.part t) := by
  refine le_antisymm ?_ (sup_le
    (inf_le_inf_left _ (S.part_mono Set.subset_union_left))
    (inf_le_inf_left _ (S.part_mono Set.subset_union_right)))
  rw [← (ha.inf (S.stable_part (s ∪ t))).part_add_compl s]
  have h : (s ∪ t) ∩ sᶜ ⊆ t := fun _ hi => hi.1.resolve_left hi.2
  rw [inf_assoc, inf_assoc _ _ (S.part sᶜ), ← part_inter (t := sᶜ)]
  exact sup_le_sup (inf_le_inf_left _ inf_le_right) (inf_le_inf_left _ (S.part_mono h))

end Split

namespace Split

/-- Termwise direct sum. -/
def prod (S : Split X ι) (T : Split Y ι) : Split (bip X Y) ι where
  proj s := bip.map (S.proj s) (T.proj s)
  proj_univ := by simp
  proj_empty := bip.ext_in (by simp) (by simp)
  proj_seq s t := by simp [bip.map_seq_map, proj_seq]
  proj_add_compl s := by apply bip.ext_in <;> simp [Mor.add_seq, ← Mor.seq_add]

omit [Abel C] in
@[simp] theorem proj_prod (S : Split X ι) (T : Split Y ι) (s : Set ι) :
    (S.prod T).proj s = bip.map (S.proj s) (T.proj s) := rfl

@[simp] theorem part_prod (S : Split X ι) (T : Split Y ι) (s : Set ι) :
    (S.prod T).part s = (S.part s).prod (T.part s) := by
  ext p
  rw [← bip.pair_eta p]
  simp [mem_part, -bip.pair_eta]

@[simp] theorem block_prod (S : Split X ι) (T : Split Y ι) (i) :
    (S.prod T).block i = (S.block i).prod (T.block i) := S.part_prod T _

end Split

namespace RelA

variable {R R' : RelA X Y} {S : Split X ι} {T : Split Y ι}

theorem stable_sb_iff : (S.prod T).Stable R.sb ↔ R.Blockwise S T := by
  constructor
  · intro h s x y hr
    simpa using h s (pair_mem_sb.mpr hr)
  · intro h s p hp
    simpa using h s hp

theorem Blockwise.stable_sb (h : R.Blockwise S T) : (S.prod T).Stable R.sb :=
  stable_sb_iff.mpr h

theorem Blockwise.inf (h : R.Blockwise S T) (h' : R'.Blockwise S T) :
    (R ⊓ R').Blockwise S T := stable_sb_iff.mp (h.stable_sb.inf h'.stable_sb)

theorem Blockwise.sup (h : R.Blockwise S T) (h' : R'.Blockwise S T) :
    (R ⊔ R').Blockwise S T := by
  rw [← stable_sb_iff, sb_sup]
  exact h.stable_sb.sup h'.stable_sb

@[simp] theorem blockwise_top : (⊤ : RelA X Y).Blockwise S T := by simp [← stable_sb_iff]

@[simp] theorem blockwise_bot : (⊥ : RelA X Y).Blockwise S T := by simp [← stable_sb_iff]

theorem Blockwise.stable_push (h : R.Blockwise S T) {A : Sb X} (ha : S.Stable A) :
    T.Stable (R.push A) :=
  fun s _ ⟨_, h₁, h₂⟩ => ⟨_, ha _ h₁, h s h₂⟩

theorem Blockwise.stable_pull (h : R.Blockwise S T) {B : Sb Y} (hb : T.Stable B) :
    S.Stable (R.pull B) := h.flip.stable_push hb

theorem Blockwise.range (h : R.Blockwise S T) : T.Stable R.range := by
  simpa using h.stable_push S.stable_top

theorem Blockwise.dom (h : R.Blockwise S T) : S.Stable R.dom := h.flip.range

theorem Blockwise.mulVal (h : R.Blockwise S T) : T.Stable R.mulVal := by
  simpa using h.stable_push S.stable_bot

theorem Blockwise.ker (h : R.Blockwise S T) : S.Stable R.ker := h.flip.mulVal

/-- Restrict a relation to given subobjects. -/
def onSb (R : RelA X Y) (A : Sb X) (B : Sb Y) : RelA X Y :=
  ⟨fun x y => R x y ∧ x ∈ A ∧ y ∈ B, R.sb.isSb_inf (A.prod B)⟩

@[simp] theorem onSb_rel {A B x y} : R.onSb A B x y ↔ R x y ∧ x ∈ A ∧ y ∈ B := .rfl

@[simp] theorem sb_onSb (A B) : (R.onSb A B).sb = R.sb ⊓ A.prod B := rfl

theorem onSb_le (R : RelA X Y) (A B) : R.onSb A B ≤ R := fun _ _ => And.left

theorem Blockwise.onSb (h : R.Blockwise S T) {A B} (ha : S.Stable A) (hb : T.Stable B) :
    (R.onSb A B).Blockwise S T :=
  fun s _ _ h' => ⟨h s h'.1, ha s h'.2.1, hb s h'.2.2⟩

theorem blockwise_onSb_block (R : RelA X Y) (S : Split X ι) (T : Split Y ι) (i) :
    (R.onSb (S.block i) (T.block i)).Blockwise S T := by
  rw [← stable_sb_iff, sb_onSb, ← Split.block_prod]
  exact Split.stable_of_le_block _ _ inf_le_right

theorem onSb_push (A B U) :
    (R.onSb A B).push U = R.push (U ⊓ A) ⊓ B :=
  Sb.ext fun _ => ⟨fun ⟨_, hu, hr, ha, hb⟩ => ⟨⟨_, ⟨hu, ha⟩, hr⟩, hb⟩,
    fun ⟨⟨_, ⟨hu, ha⟩, hr⟩, hb⟩ => ⟨_, hu, hr, ha, hb⟩⟩

theorem Blockwise.part_push (h : R.Blockwise S T) {A : Sb X} (ha : S.Stable A) (s : Set ι) :
    (R.onSb (S.part s) (T.part s)).push A = R.push A ⊓ T.part s := by
  rw [onSb_push]
  refine le_antisymm (inf_le_inf_right _ (R.push_mono inf_le_left)) ?_
  rintro _ ⟨⟨_, ha', hr⟩, hp⟩
  exact ⟨⟨_, ⟨ha s ha', S.proj_mem _ _⟩, T.proj_of_mem hp ▸ h s hr⟩, hp⟩

theorem Blockwise.part_seq {R' : RelA Y Z} {U : Split Z ι}
    (h : R.Blockwise S T) (h' : R'.Blockwise T U) (s : Set ι) :
    (R ≫ᵣ R').onSb (S.part s) (U.part s) =
      (R.onSb (S.part s) (T.part s) ≫ᵣ R'.onSb (T.part s) (U.part s)) := by
  apply le_antisymm
  · rintro _ _ ⟨⟨_, hr, hr'⟩, hs, hu⟩
    exact ⟨_, ⟨S.proj_of_mem hs ▸ h s hr, hs, T.proj_mem _ _⟩,
      U.proj_of_mem hu ▸ h' s hr', T.proj_mem _ _, hu⟩
  · rintro _ _ ⟨_, ⟨hr, hs, -⟩, hr', -, hu⟩
    exact ⟨⟨_, hr, hr'⟩, hs, hu⟩

end RelA

namespace Mor

/-- Morphism split by blocks. -/
def Blockwise (f : Mor X Y) (S : Split X ι) (T : Split Y ι) : Prop :=
  ∀ s : Set ι, S.proj s ≫ₐ f = f ≫ₐ T.proj s

variable {S : Split X ι} {T : Split Y ι} {f : Mor X Y}

omit [Abel C] in
theorem blockwise_aid (S : Split X ι) : (aid X).Blockwise S S := fun _ => by simp

omit [Abel C] in
theorem Blockwise.seq {U : Split Z ι} {g : Mor Y Z} (h : f.Blockwise S T)
    (h' : g.Blockwise T U) : (f ≫ₐ g).Blockwise S U :=
  fun s => by rw [← seq_assoc, h, seq_assoc, h', seq_assoc]

omit [Abel C] in
theorem Blockwise.map (h : f.Blockwise S T) (g : ι → κ) :
    f.Blockwise (S.map g) (T.map g) := fun s => h (g ⁻¹' s)

theorem Blockwise.apply (h : f.Blockwise S T) (s : Set ι) (x : El X) :
    f (S.proj s x) = T.proj s (f x) := by rw [← seq_apply, h, seq_apply]

theorem Blockwise.asRel (h : f.Blockwise S T) : f.asRel.Blockwise S T := by
  intro s x y hr
  rw [RelA.asRel_rel] at *
  rw [h.apply, hr]

@[simp] theorem asRel_blockwise : f.asRel.Blockwise S T ↔ f.Blockwise S T :=
  ⟨fun h s => Mor.ext fun x => by simpa using h s (x := x) (y := f x) rfl, Blockwise.asRel⟩

theorem Blockwise.part (h : f.Blockwise S T) (s : Set ι) :
    f.Sends (S.part s) (T.part s) := by
  rintro _ ⟨_, rfl⟩
  rw [h.apply]
  exact T.proj_mem _ _

theorem Blockwise.block (h : f.Blockwise S T) (i) :
    f.Sends (S.block i) (T.block i) := h.part _

theorem blockwise_iff_part :
    f.Blockwise S T ↔ ∀ s, f.Sends (S.part s) (T.part s) := by
  refine ⟨Blockwise.part, fun h s => Mor.ext fun x => ?_⟩
  simp only [seq_apply]
  conv_rhs =>
    rw [← S.proj_add_compl_apply s x, map_add, map_add, T.proj_of_mem (h s (S.proj_mem _ _)),
      T.proj_eq_zero.mpr (h sᶜ (S.proj_mem _ _)), add_zero]

theorem Blockwise.part_push (h : f.Blockwise S T) {A} (ha : S.Stable A) (s : Set ι) :
    f.push A ⊓ T.part s = f.push (A ⊓ S.part s) := by
  have hb : T.Stable (f.push A) := h.asRel.stable_push ha
  rw [← hb.push, ← ha.push, ← seq_push, ← h, seq_push]

theorem Blockwise.inv {e : IsoA X Y} (h : e.hom.Blockwise S T) : e.inv.Blockwise T S := by
  simpa [RelA.flip_asRel] using h.asRel.flip

end Mor
end OAI.NumberTheory.Langlands
