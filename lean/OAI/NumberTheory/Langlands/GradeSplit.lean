module

public import OAI.NumberTheory.Langlands.GradeBasic

/-!
# Self grading from a splitting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


open Finset
namespace Split

variable [LinearOrder ι] (S : Split X ι)

/-- Partial quotient, restriction of a block projector. -/
def cut (i : ι) : RelA X X := (S.proj {i}).asRel.onSb (S.part (Set.Iic i)) ⊤

theorem cut_rel {i x y} : S.cut i x y ↔ x ∈ S.part (Set.Iic i) ∧ S.proj {i} x = y := by
  simp [cut, and_comm]

theorem cut_self {i x} (h : x ∈ S.block i) : S.cut i x x :=
  S.cut_rel.mpr ⟨S.block_le_part Set.self_mem_Iic h, S.proj_of_mem h⟩

@[simp] theorem dom_cut (i) : (S.cut i).dom = S.part (Set.Iic i) := by
  ext; simp [RelA.mem_dom, cut_rel]

@[simp] theorem ker_cut (i) : (S.cut i).ker = S.part (Set.Iio i) := by
  have he : Set.Iio i = Set.Iic i ∩ {i}ᶜ := by ext; simp [lt_iff_le_and_ne]
  rw [he, part_inter]
  ext; simp [RelA.mem_ker, cut_rel]

@[simp] theorem range_cut (i) : (S.cut i).range = S.block i := by
  refine le_antisymm ?_ (fun _ h => ⟨_, S.cut_self h⟩)
  rintro y ⟨x, h⟩
  rw [← (S.cut_rel.mp h).2]
  exact S.proj_mem _ _

@[simp] theorem mulVal_cut (i) : (S.cut i).mulVal = ⊥ := by
  ext; simp [RelA.mem_mulVal, cut_rel, eq_comm]


theorem cut_iff {i x y} : S.cut i x y ↔ x - y ∈ S.part (Set.Iio i) ∧ y ∈ S.block i := by
  rw [← ker_cut]
  constructor
  · intro h
    have hy : y ∈ S.block i := by rw [← range_cut]; exact ⟨_, h⟩
    exact ⟨(S.cut _).sub_mem_ker h (S.cut_self hy), hy⟩
  · rintro ⟨hx, hy⟩
    simpa using (S.cut _).add_of_mem_ker (S.cut_self hy) hx

theorem cut_push_eq (i) (A) :
    (S.cut i).push A = (S.proj {i}).push (A ⊓ S.part (Set.Iic i)) := by
  simp [cut, RelA.onSb_push]

theorem cut_push (i) (A) :
    (S.cut i).push A = (A ⊔ S.part (Set.Iio i)) ⊓ S.block i := by
  ext; simp [RelA.mem_push, cut_iff, Sb.mem_sup_iff, ← exists_and_right, and_assoc]
  refine exists_congr fun x => and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor <;> intro h <;> simpa using (S.part _).neg_mem h

variable [Fintype ι]

/-- Prefix filtration of a splitting, with associated graded the same object. -/
def grading : Grading X X ι where
  split := S
  cut := S.cut
  range := S.range_cut
  mulVal := S.mulVal_cut
  ker i := by
    simp only [ker_cut, dom_cut]
    apply le_antisymm
    · refine S.part_le _ fun j hj => ?_
      exact le_sup_of_le (mem_filter.mpr ⟨mem_univ j, hj⟩) (S.block_le_part le_rfl)
    · exact Finset.sup_le fun _ hj =>
        S.part_mono fun _ hk => lt_of_le_of_lt hk (mem_filter.mp hj).2
  total := by
    simp only [dom_cut]
    rw [← S.part_univ]
    exact le_antisymm (by simp) (S.part_le _ fun i _ =>
      le_sup_of_le (mem_univ i) (S.block_le_part le_rfl))


@[simp] theorem split_grading : S.grading.split = S := rfl
@[simp] theorem cut_grading : S.grading.cut = S.cut := rfl

theorem grading_grSub (A) : S.grading.grSub A =
    univ.sup fun i => (S.proj {i}).push (A ⊓ S.part (Set.Iic i)) := by
  simp [Grading.grSub, cut_push_eq]

@[simp] theorem grSub_inf_block (A) (i) :
    S.grading.grSub A ⊓ S.block i = (S.cut i).push A :=
  S.grading.grSub_inf_block ..

variable {S} {T : Split Y ι}

theorem Stable.grade {A} (h : S.Stable A) : S.grading.grSub A = A := by
  apply le_antisymm
  · rw [Grading.grSub_le, cut_grading]
    rintro i y ⟨x, hx, hc⟩
    rw [← (S.cut_rel.mp hc).2]
    exact h _ hx
  · exact h.le_of_block fun i x hx =>
      S.grading.le_grSub _ _ ⟨_, hx.1, S.cut_self hx.2⟩

@[simp] theorem grSub_eq_self (A) : S.grading.grSub A = A ↔ S.Stable A :=
  ⟨fun h => h ▸ S.grading.stable_grSub _, Stable.grade⟩

@[simp] theorem grSub_grSub (A) :
    S.grading.grSub (S.grading.grSub A) = S.grading.grSub A :=
  (S.grading.stable_grSub _).grade

theorem _root_.OAI.NumberTheory.Langlands.Mor.Blockwise.maps {f : Mor X Y} (h : f.Blockwise S T) :
    S.grading.Maps T.grading f f := by
  intro i x y
  simp only [cut_grading, cut_iff, ← Mor.map_sub]
  exact fun ⟨hxy, hy⟩ => ⟨h.part _ hxy, h.block _ hy⟩


theorem grading_blockwise {U : Split X κ} (h : ∀ s, (U.proj s).Blockwise S S) :
    S.grading.Blockwise U U := fun i s => (h s).maps i

theorem self_blockwise (S : Split X ι) : S.grading.Blockwise S S :=
  grading_blockwise fun s t => by rw [proj_seq, proj_seq, Set.inter_comm]

theorem _root_.OAI.NumberTheory.Langlands.Grading.ext_cut {G H : Grading X Y ι}
    (h : ∀ i, G.cut i = H.cut i) : G = H := by
  have hs : G.split = H.split :=
    ext_block fun i => by rw [← G.range, ← H.range, h]
  cases G; cases H
  congr
  exact funext h

variable (S T)

theorem grading_prod : (S.prod T).grading = S.grading.prod T.grading := by
  refine Grading.ext_cut fun i => ?_
  ext
  simp [cut_iff]
  exact and_and_and_comm

variable {S T}

theorem _root_.OAI.NumberTheory.Langlands.RelA.Blockwise.grade {R : RelA X Y} (h : R.Blockwise S T) :
    S.grading.grRel T.grading R = R := by
  apply (RelA.sbIso X Y).injective
  change RelA.sb _ = R.sb
  rw [Grading.sb_grRel, ← grading_prod]
  exact h.stable_sb.grade


@[simp] theorem grRel_eq_self (R) : S.grading.grRel T.grading R = R ↔ R.Blockwise S T :=
  ⟨fun h => h ▸ S.grading.blockwise_grRel _ _, RelA.Blockwise.grade⟩

@[simp] theorem grRel_grRel (R) :
    S.grading.grRel T.grading (S.grading.grRel T.grading R) = S.grading.grRel T.grading R :=
  (S.grading.blockwise_grRel T.grading R).grade

end Split

namespace Grading

variable [Fintype ι] [LinearOrder ι] (G : Grading X Y ι) {A : Sb X}

theorem push_of_le_ker {i} (h : A ≤ (G.cut i).ker) : (G.cut i).push A = ⊥ :=
  bot_unique (((G.cut i).push_mono h).trans (by simp [mulVal]))

theorem push_of_dom_le {i} (h : (G.cut i).dom ≤ A) :
    (G.cut i).push A = G.split.block i :=
  le_antisymm (G.push_le_block ..) (by simpa [range] using (G.cut i).push_mono h)

theorem grSub_eq_part {s : Set ι} (h : ∀ i ∈ s, (G.cut i).dom ≤ A)
    (h' : ∀ i ∉ s, A ≤ (G.cut i).ker) : G.grSub A = G.split.part s := by
  apply le_antisymm
  · refine G.grSub_le.mpr fun i => ?_
    by_cases hi : i ∈ s
    · exact (G.push_le_block ..).trans (G.split.block_le_part hi)
    · rw [G.push_of_le_ker (h' i hi)]; exact bot_le
  · refine G.split.part_le s fun i hi => ?_
    rw [← G.push_of_dom_le (h i hi)]
    exact G.le_grSub ..


theorem grSub_dom (i) : G.grSub (G.cut i).dom = G.split.part (Set.Iic i) :=
  G.grSub_eq_part (fun _ hj => G.dom_mono hj) fun _ hj => G.dom_le_ker (not_le.mp hj)

theorem grSub_ker (i) : G.grSub (G.cut i).ker = G.split.part (Set.Iio i) :=
  G.grSub_eq_part (fun _ hj => G.dom_le_ker hj) fun _ hj => G.ker_mono (not_lt.mp hj)

theorem grSub_sup (h : ∀ i, A ≤ (G.cut i).dom ∨ (G.cut i).dom ≤ A) (B) :
    G.grSub (A ⊔ B) = G.grSub A ⊔ G.grSub B := by
  refine le_antisymm (G.grSub_le.mpr fun i => ?_)
    (sup_le (G.grSub_mono le_sup_left) (G.grSub_mono le_sup_right))
  rcases h i with hi|hi
  · rw [RelA.push_sup _ hi]
    exact sup_le_sup (G.le_grSub ..) (G.le_grSub ..)
  · refine (G.push_le_block ..).trans (le_sup_of_le_left ?_)
    rw [← G.push_of_dom_le hi]
    exact G.le_grSub ..

theorem grSub_inf (h : ∀ i, A ≤ (G.cut i).dom ∨ (G.cut i).dom ≤ A) (B) :
    G.grSub (A ⊓ B) = G.grSub A ⊓ G.grSub B := by
  refine le_antisymm (le_inf (G.grSub_mono inf_le_left) (G.grSub_mono inf_le_right))
    (((G.stable_grSub _).inf (G.stable_grSub _)).le_of_block fun i => ?_)

  have he := inf_inf_inf_comm (G.grSub A) (G.grSub B) (G.split.block i) (G.split.block i)
  rw [inf_idem] at he
  rw [he, grSub_inf_block, grSub_inf_block]
  by_cases hi : A ≤ (G.cut i).ker
  · rw [G.push_of_le_ker hi, bot_inf_eq]; exact bot_le
  · have hki : (G.cut i).ker ≤ A := by
      rw [G.ker]
      exact Finset.sup_le fun j hj =>
        (h j).resolve_left fun he => hi (he.trans (G.dom_le_ker (mem_filter.mp hj).2))
    rw [← RelA.push_inf _ hki]
    exact G.le_grSub ..

theorem grSub_inf_dom (A) (i) :
    G.grSub (A ⊓ (G.cut i).dom) = G.grSub A ⊓ G.split.part (Set.Iic i) := by
  rw [inf_comm, G.grSub_inf, G.grSub_dom, inf_comm]
  exact fun j => (le_total i j).imp (fun h => G.dom_mono h) fun h => G.dom_mono h

theorem grSub_sup_dom (A) (i) :
    G.grSub (A ⊔ (G.cut i).dom) = G.grSub A ⊔ G.split.part (Set.Iic i) := by
  rw [sup_comm, G.grSub_sup, G.grSub_dom, sup_comm]
  exact fun j => (le_total i j).imp (fun h => G.dom_mono h) fun h => G.dom_mono h

end Grading
end OAI.NumberTheory.Langlands
