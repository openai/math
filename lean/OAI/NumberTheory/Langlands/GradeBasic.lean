module

public import OAI.NumberTheory.Langlands.Grading.Grade
public import OAI.NumberTheory.Langlands.SplitFinite
import OAI.NumberTheory.Langlands.Sb.Prod

/-!
# Algebra of finite gradings

Maps are pairs of arrows compatible with the quotient maps on the filtration.
We do not require strictness. In particular the second arrow on associated graded
is uniquely determined by the first.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


open Finset

namespace Grading

variable [Fintype ι] [LinearOrder ι] (G : Grading X Y ι) (H : Grading Z W ι)

theorem block {i} {x y} (h : G.cut i x y) : y ∈ G.split.block i := by
  rw [← G.range]
  exact ⟨_, h⟩

theorem unique {i} {x y y'} (h : G.cut i x y) (h' : G.cut i x y') : y = y' :=
  (G.cut _).eq_of_mulVal_bot (G.mulVal _) h h'

theorem dom_le_ker {i j} (h : i < j) : (G.cut i).dom ≤ (G.cut j).ker := by
  rw [G.ker]
  exact le_sup (f := fun i => (G.cut i).dom) (by simpa)

theorem dom_mono : Monotone fun i => (G.cut i).dom :=
  monotone_iff_forall_lt.mpr fun _ _ h => (G.dom_le_ker h).trans (G.cut _).ker_le_dom

theorem ker_mono : Monotone fun i => (G.cut i).ker :=
  monotone_iff_forall_lt.mpr fun _ _ h => (G.cut _).ker_le_dom.trans (G.dom_le_ker h)

theorem push_le_block (i) (A) : (G.cut i).push A ≤ G.split.block i := by
  rw [← G.range]
  exact RelA.push_le_range ..

theorem le_grSub (A) (i) : (G.cut i).push A ≤ G.grSub A :=
  le_sup (f := fun i => (G.cut i).push A) (mem_univ i)

theorem grSub_le {A B} : G.grSub A ≤ B ↔ ∀ i, (G.cut i).push A ≤ B := by
  simp [grSub]

theorem grSub_mix (A) : G.grSub A = G.split.mix fun i => (G.cut i).push A := by
  apply le_antisymm
  · refine G.grSub_le.mpr fun i => ?_
    simpa only [inf_eq_left.mpr (G.push_le_block i A)] using
      G.split.le_mix (fun i => (G.cut i).push A) i
  · exact (G.split.mix_le_iff _).mpr fun i => inf_le_left.trans (G.le_grSub A i)

theorem stable_grSub (A) : G.split.Stable (G.grSub A) := by
  rw [grSub_mix]
  exact G.split.stable_mix _

@[simp] theorem grSub_inf_block (A) (i) : G.grSub A ⊓ G.split.block i = (G.cut i).push A := by
  rw [grSub_mix, Split.mix_inf_block, inf_eq_left.mpr (G.push_le_block i A)]

theorem mem_grSub {y} {A} : y ∈ G.grSub A ↔
    ∀ i, ∃ x ∈ A, G.cut i x (G.split.proj {i} y) := by rw [grSub_mix]; rfl

theorem grSub_mono : Monotone G.grSub :=
  fun _ _ h => G.grSub_le.mpr fun i => ((G.cut i).push_mono h).trans (G.le_grSub _ _)

@[simp] theorem grSub_bot : G.grSub ⊥ = ⊥ := by simp [grSub, mulVal]
@[simp] theorem grSub_top : G.grSub ⊤ = ⊤ := by simp [grSub, range]


private theorem prod_finset_sup (A : κ → Sb X) (B : κ → Sb Y) (s : Finset κ) :
    (s.sup A).prod (s.sup B) = s.sup fun i => (A i).prod (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih => simp [Sb.prod_sup, ih]

/-- Product grading. -/
def prod : Grading (bip X Z) (bip Y W) ι where
  split := G.split.prod H.split
  cut i := (G.cut i).prod (H.cut i)
  range := by simp [range]
  mulVal := by simp [mulVal]
  ker := by simp [ker, prod_finset_sup]
  total := by simp [← prod_finset_sup, total]

@[simp] theorem split_prod : (G.prod H).split = G.split.prod H.split := rfl
@[simp] theorem cut_prod (i) : (G.prod H).cut i = (G.cut i).prod (H.cut i) := rfl

theorem _root_.OAI.NumberTheory.Langlands.bip.exists_pair_iff (P : El (bip X Y) → Prop) :
    (∃ p, P p) ↔ ∃ x y, P (bip.pair x y) :=
  ⟨fun ⟨p, h⟩ => ⟨_, _, (bip.pair_eta p).symm ▸ h⟩, fun ⟨_, _, h⟩ => ⟨_, h⟩⟩

variable (R : RelA X Z)

theorem sb_grRel : (G.grRel H R).sb = (G.prod H).grSub R.sb := by simp [grRel, grSub, RelA.prod_push]

theorem grRel_rel {y w} : G.grRel H R y w ↔
    ∀ i, ∃ x z, R x z ∧ G.cut i x (G.split.proj {i} y) ∧ H.cut i z (H.split.proj {i} w) := by
  rw [← RelA.pair_mem_sb, sb_grRel, mem_grSub]
  simp [bip.exists_pair_iff]

theorem grRel_mono : Monotone (G.grRel H) := by
  intro R R' h
  rw [← RelA.sb_le, sb_grRel, sb_grRel]
  exact (G.prod H).grSub_mono (RelA.sb_le.mpr h)


theorem grRel_le {R : RelA X Z} {S : RelA Y W} : G.grRel H R ≤ S ↔
    ∀ i, (G.cut i).flip ≫ᵣ R ≫ᵣ H.cut i ≤ S := by
  rw [← RelA.sb_le]
  simp [grRel]

theorem le_grRel {i} {x y z w} (hr : R x z) (hg : G.cut i x y) (hh : H.cut i z w) :
    G.grRel H R y w :=
  G.grRel_le H |>.mp le_rfl i ⟨_, hg, _, hr, hh⟩

theorem blockwise_grRel : (G.grRel H R).Blockwise G.split H.split := by
  rw [← RelA.stable_sb_iff, sb_grRel]
  exact (G.prod H).stable_grSub _

@[simp] theorem grRel_flip : H.grRel G R.flip = (G.grRel H R).flip := by
  ext
  simp only [grRel_rel, RelA.flip_rel]
  exact forall_congr' fun i => ⟨fun ⟨_, _, h, h₁, h₂⟩ => ⟨_, _, h, h₂, h₁⟩,
    fun ⟨_, _, h, h₁, h₂⟩ => ⟨_, _, h, h₂, h₁⟩⟩


theorem dom_grRel_le : (G.grRel H R).dom ≤ G.grSub R.dom := by
  rintro y ⟨w, h⟩
  refine G.mem_grSub.mpr fun i => ?_
  obtain ⟨_, _, hr, hg, _⟩ := (G.grRel_rel H R).mp h i
  exact ⟨_, ⟨_, hr⟩, hg⟩

theorem range_grRel_le : (G.grRel H R).range ≤ H.grSub R.range := by
  simpa using H.dom_grRel_le G R.flip

theorem le_ker_grRel : G.grSub R.ker ≤ (G.grRel H R).ker := by
  rw [grSub_le]
  rintro i y ⟨x, hx, hg⟩
  exact G.le_grRel H R hx hg (H.cut i).zero

theorem le_mulVal_grRel : H.grSub R.mulVal ≤ (G.grRel H R).mulVal := by
  simpa using H.le_ker_grRel G R.flip

theorem grRel_prod {X' Y' Z' W'} (G' : Grading X' Y' ι) (H' : Grading Z' W' ι)
    (R' : RelA X' Z') :
    (G.prod G').grRel (H.prod H') (R.prod R') = (G.grRel H R).prod (G'.grRel H' R') := by
  ext
  simp [grRel_rel, bip.exists_pair_iff, ← forall_and]
  exact forall_congr' fun i =>
    ⟨fun ⟨_, _, _, _, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩ =>
        ⟨⟨_, _, h₁, h₃, h₅⟩, _, _, h₂, h₄, h₆⟩,
     fun ⟨⟨_, _, h₁, h₃, h₅⟩, _, _, h₂, h₄, h₆⟩ =>
        ⟨_, _, _, _, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩⟩


/-- Compatible pair of arrows: on the objects and on their associated graded. -/
def Maps (f : Mor X Z) (g : Mor Y W) : Prop := ∀ i, (G.cut i).Maps (H.cut i) f g

theorem maps_aid : G.Maps G (aid X) (aid Y) := fun _ _ _ h => by simpa
theorem maps_zero : G.Maps H 0 0 := fun _ _ _ _ => by simp

variable {G H} {f : Mor X Z} {g : Mor Y W}

namespace Maps

theorem seq {X' Y'} {G' : Grading X' Y' ι} {f' : Mor Z X'} {g' : Mor W Y'}
    (h : G.Maps H f g) (h' : H.Maps G' f' g') :
    G.Maps G' (f ≫ₐ f') (g ≫ₐ g') :=
  fun i _ _ hh => by simpa using h' i (h i hh)

theorem add {f' g'} (h : G.Maps H f g) (h' : G.Maps H f' g') :
    G.Maps H (f + f') (g + g') :=
  fun i _ _ hh => by simpa using (H.cut i).add (h i hh) (h' i hh)

theorem blockwise (h : G.Maps H f g) : g.Blockwise G.split H.split := by
  rw [Mor.blockwise_iff_block]
  intro i
  rw [← G.range]
  rintro _ ⟨_, hh⟩
  exact H.block (h i hh)

theorem sends (h : G.Maps H f g) {A B} (hf : f.Sends A B) :
    g.Sends (G.grSub A) (H.grSub B) := by
  change G.grSub A ≤ g.pull _
  rw [grSub_le]
  rintro i _ ⟨_, hx, hg⟩
  exact H.le_grSub _ _ ⟨_, hf hx, h i hg⟩


theorem rel (h : G.Maps H f g)
    {X' Y' Z' W'} {G' : Grading X' Y' ι} {H' : Grading Z' W' ι} {f' g'}
    (h' : G'.Maps H' f' g') {R : RelA X X'} {S : RelA Z Z'} (hf : R.Maps S f f') :
    (G.grRel G' R).Maps (H.grRel H' S) g g' := by
  intro y y' hr
  refine (H.grRel_rel ..).mpr fun i => ?_
  obtain ⟨_, _, hR, hg, hg'⟩ := (G.grRel_rel ..).mp hr i
  rw [← h.blockwise.apply, ← h'.blockwise.apply]
  exact ⟨_, _, hf hR, h i hg, h' i hg'⟩

theorem unique {g'} (h : G.Maps H f g) (h' : G.Maps H f g') : g = g' := by
  apply G.split.ext_mor_block
  intro i; rw [← G.range]
  rintro y ⟨_, hg⟩
  exact H.unique (h i hg) (h' i hg)

theorem grRel (h : G.Maps H f g) : G.grRel H f.asRel = g.asRel := by
  apply le_antisymm
  · rw [grRel_le]
    rintro i y w ⟨x, hg, _, rfl, hh⟩
    exact H.unique (h i hg) hh
  · rintro y _ rfl
    refine (G.grRel_rel ..).mpr fun i => ?_
    have hm := G.split.proj_mem ({i}) y
    rw [← Split.block, ← G.range] at hm
    obtain ⟨_, hg⟩ := hm
    rw [← h.blockwise.apply]
    exact ⟨_, _, rfl, hg, h i hg⟩

end Maps


@[simp] theorem grRel_refl : G.grRel G (.refl X) = .refl Y := by simpa using G.maps_aid.grRel

/-- A morphism preserves the filtrations. -/
def Filtered (G : Grading X Y ι) (H : Grading Z W ι) (f : Mor X Z) : Prop :=
  ∀ i, f.Sends (G.cut i).dom (H.cut i).dom

theorem Maps.filtered (h : G.Maps H f g) : G.Filtered H f :=
  fun i _ ⟨_, hx⟩ => ⟨_, h i hx⟩

namespace Filtered

theorem ker (h : G.Filtered H f) (i) : f.Sends (G.cut i).ker (H.cut i).ker := by
  rw [Mor.sends_iff_pull, G.ker]
  exact Finset.sup_le fun j hj _ hx => H.dom_le_ker (mem_filter.mp hj).2 (h j hx)

theorem exists_maps (h : G.Filtered H f) : ∃ g, G.Maps H f g := by
  have hd : (G.grRel H f.asRel).dom = ⊤ := by
    refine top_unique (G.split.stable_top.le_of_block fun i => ?_)
    rw [← G.range]
    rintro y ⟨_, x, hg⟩
    obtain ⟨_, hh⟩ := h i ⟨_, hg⟩
    exact ⟨_, G.le_grRel H _ rfl hg hh⟩
  have hm : (G.grRel H f.asRel).mulVal = ⊥ := by
    refine bot_unique fun w hw => H.split.mem_of_proj fun i => ?_
    obtain ⟨_, _, rfl, hg, hh⟩ := (G.grRel_rel ..).mp hw i
    rw [Mor.map_zero] at hg
    exact Sb.mem_bot.mpr (H.unique hh (h.ker i hg))

  obtain ⟨g, he⟩ := (G.grRel H f.asRel).exists_mor hd hm
  refine ⟨g, fun i x y hg => ?_⟩
  obtain ⟨w, hh⟩ := h i ⟨_, hg⟩
  have : g y = w := by
    rw [← RelA.asRel_rel, he]
    exact G.le_grRel H _ rfl hg hh
  rwa [this]

/-- Induced map on associated graded. -/
def grMap (h : G.Filtered H f) : Mor Y W := h.exists_maps.choose

theorem maps (h : G.Filtered H f) : G.Maps H f h.grMap := h.exists_maps.choose_spec

end Filtered

theorem Maps.agree {f' g'} (h : G.Maps H f g) (h' : G.Maps H f' g')
    {A : Sb X} (hf : ∀ x ∈ A, f x = f' x) :
    ∀ y ∈ G.grSub A, g y = g' y := by
  suffices G.grSub A ≤ ⟨_, IsSb.eq g g'⟩ from fun _ hy => this hy
  rw [grSub_le]
  rintro i y ⟨x, hx, hg⟩
  exact H.unique (h i hg) (hf _ hx ▸ h' i hg)

variable {S : Split X κ} {T : Split Y κ}

namespace Blockwise

variable (h : G.Blockwise S T)
include h

theorem map {μ : Type*} (f : κ → μ) : G.Blockwise (S.map f) (T.map f) :=
  fun i => (h i).map f

theorem maps (s) : G.Maps G (S.proj s) (T.proj s) := fun i => h i s

theorem stable_dom (i) : S.Stable (G.cut i).dom := (h i).dom

theorem unique {T'} (h' : G.Blockwise S T') : T = T' :=
  Split.ext fun s => (h.maps s).unique (h'.maps s)

theorem grSub {A} (ha : S.Stable A) : T.Stable (G.grSub A) := fun s => (h.maps s).sends (ha s)

theorem grRel {S' T'} (h' : H.Blockwise S' T') {R : RelA X Z} (hr : R.Blockwise S S') :
    (G.grRel H R).Blockwise T T' :=
  fun s => (h.maps s).rel (h'.maps s) (hr s)


theorem inf_part {A} (ha : S.Stable A) (s) :
    G.grSub (A ⊓ S.part s) = G.grSub A ⊓ T.part s := by
  apply le_antisymm
  · refine le_inf (G.grSub_mono inf_le_left) (fun y hy => T.mem_part.mpr ?_)
    have he := (h.maps s).agree G.maps_aid ?_ y hy
    · simpa using he
    · exact fun x hx => by simpa using S.proj_of_mem hx.2
  · rw [← (h.grSub ha).push, ← Mor.sends_iff_push]
    exact (h.maps s).sends fun x hx => ⟨ha s hx, S.proj_mem _ _⟩

theorem part (s) : G.grSub (S.part s) = T.part s := by simpa using h.inf_part S.stable_top s

theorem block (i) : G.grSub (S.block i) = T.block i := h.part _

theorem mix [Finite κ] {U : κ → Sb X} (hu : ∀ i, S.Stable (U i)) :
    G.grSub (S.mix U) = T.mix fun i => G.grSub (U i) := by
  refine (h.grSub (S.stable_mix U)).eq_of_block (T.stable_mix _) fun i => ?_
  rw [Split.mix_inf_block, Split.block, ← h.inf_part (S.stable_mix _),
    ← h.inf_part (hu _), ← Split.block, Split.mix_inf_block]

end Blockwise


theorem exists_blockwise (h : ∀ i, S.Stable (G.cut i).dom) : ∃ T, G.Blockwise S T := by
  have hf (s) : G.Filtered G (S.proj s) := fun i => h i s
  let T : Split Y κ :=
    { proj := fun s => (hf s).grMap
      proj_univ := (hf _).maps.unique (by simpa using G.maps_aid)
      proj_empty := (hf _).maps.unique (by simpa using G.maps_zero G)
      proj_seq := fun s t => ((hf s).maps.seq (hf t).maps).unique
        (by simpa only [Split.proj_seq] using (hf (s ∩ t)).maps)
      proj_add_compl := fun s => ((hf s).maps.add (hf _).maps).unique
        (by simpa using G.maps_aid) }
  exact ⟨T, fun i s => (hf s).maps i⟩

variable (G S) (h : ∀ i, S.Stable (G.cut i).dom)

/-- Transfer a splitting through a compatible filtration. -/
def resplit : Split Y κ := (exists_blockwise h).choose

theorem blockwise_resplit : G.Blockwise S (G.resplit S h) :=
  (exists_blockwise h).choose_spec

end Grading
end OAI.NumberTheory.Langlands
