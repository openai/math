module

public import OAI.NumberTheory.Langlands.Layout.Carves
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import OAI.NumberTheory.Langlands.RelA.Distance
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage.Dial
import OAI.NumberTheory.Langlands.Basket
import OAI.NumberTheory.Langlands.Split.SplitLength
import Mathlib.Data.Fintype.BigOperators

/-!
# Hoisting an age grid

Construction of wind from

* splitting into cells,
* first age flag, respecting that split,
* complementary (opposite) age flag, not necessarily respecting it.

These data are supplied compatibly through all depth intervals.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage

open Arena

open scoped Ac

variable {C : Ac} [Abel C] [Measured C]

open BiproData in
theorem exists_split {X : C} {ι : Type} [Fintype ι] (A : ι → Sb X)
    (total : ∀ B : Sb X, (∀ i, A i ≤ B) → B = ⊤)
    (sum : ∑ i, (len C).sb (A i) = len C X) :
    ∃ S : Split X ι, ∀ i, S.block i = A i := by
  let f i := (A i).incl
  have iso : (bipro.desc f).IsIso := by
    rw [(len_faithful C).isIso_iff, Length.apply_bipro]
    have rg : (bipro.desc f).range = ⊤ := by
      refine total _ (fun i => ?_)
      rw [← (A i).range_incl, ← show _ = (A i).incl from bipro.incl_desc f i]
      exact Mor.range_seq_le _ _
    rw [Length.rk, rg, Length.sb_top]
    exact ⟨sum.symm, rfl⟩
  let P := On.ofIso iso.iso.symm
  exact ⟨P.split, fun i => by
    rw [P.block_split, show P.incl i = (A i).incl from bipro.incl_desc f i, Sb.range_incl]⟩

/-- Data on a window before critical offsets. -/
structure Rig (p : Dial) (X : Win C) where
  Cell : Type
  [finite : Fintype Cell]
  cells (I : Zone) : Split (I.atW X) Cell
  F (I : Zone) : ℕ → Sb (I.atW X)
  G (I : Zone) : ℕ → Sb (I.atW X)
  len_F (I i) (hi : i ≤ p.mesh) : (len C).sb (F I i) = p.age i * len C (I.atW X)
  mono (I) {i j} (hi : i ≤ j) (hj : j ≤ p.mesh) : F I i ≤ F I j
  stable (I i) (hi : i ≤ p.mesh) : (cells I).Stable (F I i)
  compl (I i) (hi : i ≤ p.mesh) : IsCompl (F I i) (G I i)
  ch_cells {I J : Zone} (lo : I.lo ≤ J.lo) (hi : I.hi ≤ J.hi) :
    (X.ch I.lo I.hi J.lo J.hi).Blockwise (cells I) (cells J)
  ch_F {I J : Zone} (lo : I.lo ≤ J.lo) (hi : I.hi ≤ J.hi) (i) (ok : i ≤ p.mesh) :
    (X.ch I.lo I.hi J.lo J.hi).Sends (F I i) (F J i)
  ch_G {I J : Zone} (lo : I.lo ≤ J.lo) (hi : I.hi ≤ J.hi) (i) (ok : i ≤ p.mesh) :
    (X.ch I.lo I.hi J.lo J.hi).Sends (G I i) (G J i)
  a : Cell → ℝ
  b : Cell → ℝ
  narrow (c) : p.Narrow (a c) (b c)

attribute [instance] Rig.finite

namespace Rig

variable {p : Dial} {X : Win C} (r : Rig p X) (I : Zone)

abbrev Idx := r.Cell × Fin p.mesh

theorem first : r.F I 0 = ⊥ :=
  (len_faithful C).sb_eq_zero.mp (by rw [r.len_F I 0 (Nat.zero_le _), p.age_zero, zero_mul])

theorem last : r.F I p.mesh = ⊤ :=
  (len_faithful C).sb_eq le_top (by rw [r.len_F I _ le_rfl, p.age_end, one_mul, Length.sb_top])

def other (c : r.Cell) : Sb (I.atW X) := (r.cells I).part {c}ᶜ

def deck (c : r.Cell) (i : ℕ) : Sb (I.atW X) := r.F I i ⊓ (r.cells I).block c

def rest (c : r.Cell) (i : ℕ) : Sb (I.atW X) := r.G I i ⊔ r.F I i ⊓ r.other I c

theorem deck_compl (c : r.Cell) {i} (hi : i ≤ p.mesh) :
    IsCompl (r.deck I c i) (r.rest I c i) := by
  rw [deck, rest, Split.block, other]
  apply IsCompl.of_eq
  · rw [inf_comm (r.F I i), inf_assoc, ← inf_sup_assoc_of_le _ inf_le_left,
      (r.compl I i hi).inf_eq_bot, bot_sup_eq, inf_comm (r.F I i), ← inf_assoc,
      ((r.cells I).compl_part _).inf_eq_bot, bot_inf_eq]
  · rw [sup_comm (r.G I i), ← sup_assoc, (r.stable I i hi).part_add_compl,
      (r.compl I i hi).sup_eq_top]

def slice (j : r.Idx) : Sb (I.atW X) :=
  r.deck I j.1 (j.2.val + 1) ⊓ r.rest I j.1 j.2

theorem deck_succ (c : r.Cell) (i : Fin p.mesh) :
    r.deck I c (i.val+1) = r.slice I (c,i) ⊔ r.deck I c i := by
  have mono : r.deck I c i ≤ r.deck I c (i.val+1) :=
    inf_le_inf_right _ (r.mono I (Nat.le_succ _) i.isLt)
  change _ = r.deck I c _ ⊓ r.rest I c i.val ⊔ _
  rw [inf_sup_assoc_of_le _ mono, (r.deck_compl I c i.isLt.le).symm.sup_eq_top, inf_top_eq]

theorem len_slice (c : r.Cell) (i : Fin p.mesh) :
    (len C).sb (r.slice I (c,i)) =
      (len C).sb (r.deck I c (i.val+1)) - (len C).sb (r.deck I c i) := by
  have h : Disjoint (r.slice I (c,i)) (r.deck I c i) :=
    (r.deck_compl I c i.isLt.le).symm.disjoint.mono_left inf_le_right
  rw [eq_sub_iff_add_eq, ← (len C).modular, ← r.deck_succ, h.eq_bot, Length.sb_bot, add_zero]

theorem len_cell (c : r.Cell) :
    ∑ i, (len C).sb (r.slice I (c,i)) = (len C).sb ((r.cells I).block c) := by
  simp only [len_slice]
  let f i := (len C).sb (r.deck I c i)
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i), Finset.sum_range_sub]
  simp [f, deck, first, last]

theorem deck_le (B : Sb (I.atW X)) (c : r.Cell) {i} (hi : i ≤ p.mesh)
    (h : ∀ j : Fin p.mesh, j.val < i → r.slice I (c,j) ≤ B) :
    r.deck I c i ≤ B := by
  induction i with
  | zero => simp [deck, first]
  | succ i ih =>
    rw [r.deck_succ I c ⟨i, hi⟩]
    exact sup_le (h _ (Nat.lt_succ_self i))
      (ih (Nat.le_of_lt hi) (fun j hj => h j (Nat.lt_succ_of_lt hj)))

theorem F_le (B : Sb (I.atW X)) {i} (hi : i ≤ p.mesh)
    (h : ∀ j : r.Idx, j.2.val < i → r.slice I j ≤ B) :
    r.F I i ≤ B :=
  (r.stable I i hi).le_of_block (fun c => r.deck_le I B c hi (fun j => h (c,j)))

theorem exists_split :
    ∃ S : Split (I.atW X) r.Idx, ∀ j, S.block j = r.slice I j := by
  refine Voyage.exists_split _ (fun B h => top_unique ?_) ?_
  · rw [← r.last I]
    exact r.F_le I B le_rfl (fun j _ => h j)
  · rw [Fintype.sum_prod_type]
    simp only [len_cell]
    exact (Split.len_eq _ _).symm

def split := (r.exists_split I).choose

theorem block (j) : (r.split I).block j = r.slice I j := (r.exists_split I).choose_spec j

theorem F_eq {i} (hi : i ≤ p.mesh) :
    r.F I i = (r.split I).part {j | j.2.val < i} := by
  apply le_antisymm (r.F_le I _ hi (fun j hj => ?_)) ((r.split I).part_le _ (fun j hj => ?_))
  · rw [← r.block]; exact (r.split I).block_le_part hj
  · rw [block]
    exact inf_le_left.trans (inf_le_left.trans (r.mono I hj hi))

theorem other_le (c) :
    r.other I c ≤ (r.split I).part {j | j.1 ≠ c} := by
  refine (r.cells I).part_le _ (fun c' ne => ?_)
  have h : (r.cells I).block c' ≤ r.deck I c' p.mesh := by rw [deck, last, top_inf_eq]
  refine h.trans (r.deck_le I _ c' le_rfl (fun j _ => ?_))
  rw [← r.block]; exact (r.split I).block_le_part ne

omit [Measured C] in
private theorem sends_sup {X Y : C} {f : Mor X Y} {A B : Sb X} {D E : Sb Y}
    (ha : f.Sends A D) (hb : f.Sends B E) : f.Sends (A ⊔ B) (D ⊔ E) := by
  rw [Mor.sends_iff_push] at *
  rw [Mor.push_sup]; exact sup_le_sup ha hb

theorem ch {I J : Zone} (lo : I.lo ≤ J.lo) (hi : I.hi ≤ J.hi) :
    (X.ch I.lo I.hi J.lo J.hi).Blockwise (r.split I) (r.split J) := by
  have cells := r.ch_cells lo hi
  rw [Mor.blockwise_iff_block]
  intro j
  rw [block, block]
  have rest : (X.ch I.lo I.hi J.lo J.hi).Sends (r.rest I j.1 j.2) (r.rest J j.1 j.2) :=
    sends_sup (r.ch_G lo hi _ j.2.isLt.le) (fun _ h =>
      ⟨r.ch_F lo hi _ j.2.isLt.le h.1, cells.part _ h.2⟩)
  exact fun _ h => ⟨⟨r.ch_F lo hi _ j.2.isLt h.1.1, cells.block _ h.1.2⟩, rest h.2⟩

theorem cut {I J : Zone} (s : J.Sub I) :
    (I.cut J X).Blockwise (r.split I) (r.split J) := by
  let K : Zone := ⟨I.lo, J.hi, s.1.trans J.le⟩
  exact (r.ch (I := K) (J := I) le_rfl s.2).asRel.flip.seq
    (r.ch (I := K) s.1 le_rfl).asRel

def wind : Wind p.pace X where
  Idx := r.Idx
  active := {j | j.2.val < p.active}
  jump j := p.jump (r.b j.1) j.2
  jump_le j := (r.narrow j.1).jump_le _
  split := r.split
  cut := r.cut
  enough I := by
    rw [← r.F_eq I p.active_le, r.len_F I _ p.active_le, p.age_active]
    change _ ≤ p.γ * _
    rw [sub_mul, one_mul, sub_sub_cancel]

/-- Sandwich for a tilt. -/
structure Tilt (d : ℝ) (Z : Sb (I.atW X)) : Prop where
  upper (c i) (hi : i ≤ p.mesh) :
    Z ≤ r.other I c ⊔ r.F I i ⊔ I.through X (d + (1 - p.age i) * r.b c)
  lower (c i) (hi : i ≤ p.mesh) :
    r.deck I c i ⊓ I.through X (d + (1 - p.age i) * r.a c) ≤ Z

theorem through_stable {d} (lo : I.lo ≤ d) (hi : d ≤ I.hi) :
    (r.split I).Stable (I.through X d) := by
  let J : Zone := ⟨I.lo, d, lo⟩
  rw [← Zone.dom_cut I J]
  exact (r.cut (I := I) (J := J) ⟨le_rfl, hi⟩).dom

theorem through_le_slack {d e} (lo : I.lo ≤ e) (step : d ≤ e + p.step)
    (hi : e + p.maxAlt ≤ I.hi) :
    I.through X d ≤ r.wind.slack I e := by
  intro x hx j
  dsimp only
  split
  next hj =>
    have u := r.narrow j.1
    have hm := u.step_le_offset (show j.2.val < p.active from hj)
    have hh := (add_le_add le_rfl (u.offset_max j.2)).trans hi
    have hl := lo.trans (le_add_of_nonneg_right (p.step_pos.le.trans hm))
    exact r.through_stable I hl hh _
      (I.through_mono X (step.trans (add_le_add le_rfl hm)) hh hx)
  · trivial

theorem proj_ker (j : r.Idx) :
    r.other I j.1 ⊔ r.F I j.2 ≤ ((r.split I).proj {j}).ker := by
  rw [Split.ker_proj, r.F_eq I j.2.isLt.le]
  exact sup_le ((r.other_le I _).trans ((r.split I).part_mono
    (Set.subset_compl_singleton_iff.mpr (not_not.mpr rfl))))
    ((r.split I).part_mono (Set.subset_compl_singleton_iff.mpr (lt_irrefl j.2.val)))

namespace Tilt

variable {r I} {d : ℝ} {Z : Sb (I.atW X)} (h : r.Tilt I d Z)
include h

theorem slack (lo : I.lo ≤ d) (hi : d + p.maxAlt ≤ I.hi) : Z ≤ r.wind.slack I d := by
  intro x hx j
  dsimp only
  split
  next hj =>
    have u := r.narrow j.1
    have hm := u.step_le_offset (show j.2.val < p.active from hj)
    have hh := (add_le_add le_rfl (u.offset_max j.2)).trans hi
    have hl := lo.trans (le_add_of_nonneg_right (p.step_pos.le.trans hm))
    have hs := r.through_stable I hl hh
    have le : Z ≤ ((r.split I).proj {j}).pull (I.through X (d + p.offset (r.b j.1) j.2)) := by
      refine (h.upper j.1 _ j.2.isLt.le).trans (sup_le ?_ ?_)
      · exact (r.proj_ker I j).trans (Mor.ker_le_pull _ _)
      · exact (I.through_mono X (add_le_add le_rfl (p.le_offset _ _)) hh).trans (hs _)
    exact le hx
  · trivial

theorem cover (hi : d + p.maxAlt ≤ I.hi) (j : r.Idx) :
    (r.wind.split I).block j ⊓ (I.through X (d + r.wind.offset j - p.γ * p.step)) ≤ Z := by
  refine le_trans (inf_le_inf ?_ ?_) (h.lower j.1 _ j.2.isLt)
  · exact (r.block I j).trans_le inf_le_left
  · have u := r.narrow j.1
    have ha : (1 - p.age (j.2.val + 1)) * r.a j.1 ≤ p.maxAlt :=
      (mul_le_of_le_one_left u.lower_pos.le
        (sub_le_self _ (p.age_mem j.2.isLt).1)).trans (u.le.trans u.upper)
    rw [add_sub_assoc]
    exact I.through_mono X (add_le_add le_rfl (u.lower_reach j.2.isLt))
      ((add_le_add le_rfl ha).trans hi)

end Tilt
end Rig
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage

namespace OAI.NumberTheory.Langlands

open scoped Ac
variable {C : Ac} [Abel C] {X Y : C} {ι : Type*}

namespace RelA

variable (ℓ : Length C ℝ) (R : RelA X Y)

theorem lattice_err_inf (A B : Sb X) :
    ℓ.sbDist (R.push (A ⊓ B)) (R.push A ⊓ R.push B) ≤ R.defect ℓ := by
  have exact' : R.push ((A ⊔ R.ker) ⊓ B) = R.push A ⊓ R.push B := by
    rw [R.push_inf le_sup_right, R.push_sup_ker]
  rw [← exact']
  refine (R.sbDist_push_right ℓ ..).trans ((ℓ.sbDist_inf_left ..).trans ?_)
  have h := ℓ.sbDist_sup_right (⊥ : Sb X) R.ker A
  rw [sup_bot_eq, ℓ.sbDist_of_le bot_le, Length.sb_bot, sub_zero] at h
  exact h.trans (R.ker_le_defect ℓ)

theorem lattice_err_sup (A B : Sb X) :
    ℓ.sbDist (R.push (A ⊔ B)) (R.push A ⊔ R.push B) ≤ R.defect ℓ := by
  have exact' : R.push ((A ⊓ R.dom) ⊔ B) = R.push A ⊔ R.push B := by
    rw [R.push_sup inf_le_right, R.push_inf_dom]
  rw [← exact']
  refine (R.sbDist_push_right ℓ ..).trans ((ℓ.sbDist_sup_left ..).trans ?_)
  have h := ℓ.sbDist_inf_right (⊤ : Sb X) R.dom A
  rw [inf_top_eq, ℓ.sbDist_comm ⊤, ℓ.sbDist_of_le le_top, Length.sb_top] at h
  exact h.trans ((sub_le_sub_left (R.rank_le_dom ℓ) _).trans (R.src_le_defect ℓ))

end RelA

namespace Layout.Carves

variable {ℓ : Length C ℝ} {L : Layout X ι} {A B : Sb X} {δ ε : ℝ}

theorem inf (h : L.Carves ℓ A δ) (k : L.Carves ℓ B ε) :
    L.Carves ℓ (A ⊓ B) (L.defect ℓ + (δ + ε)) := by
  obtain ⟨U, hu, eu⟩ := h
  obtain ⟨V, hv, ev⟩ := k
  exact ⟨_, hu.inf hv, (ℓ.sbDist_triangle ..).trans (add_le_add
    (L.pack.lattice_err_inf ℓ U V) ((ℓ.sbDist_inf ..).trans (add_le_add eu ev)))⟩

theorem sup (h : L.Carves ℓ A δ) (k : L.Carves ℓ B ε) :
    L.Carves ℓ (A ⊔ B) (L.defect ℓ + (δ + ε)) := by
  obtain ⟨U, hu, eu⟩ := h
  obtain ⟨V, hv, ev⟩ := k
  exact ⟨_, hu.sup hv, (ℓ.sbDist_triangle ..).trans (add_le_add
    (L.pack.lattice_err_sup ℓ U V) ((ℓ.sbDist_sup ..).trans (add_le_add eu ev)))⟩

end Layout.Carves
end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage.Rig

open scoped Ac
open Arena

variable {C : Ac} [Abel C] [Measured C] {κ : Type}
variable {p : Dial} {X : Win C}

/-- Low compatibility of the slice splitting. -/
theorem trim (r : Rig p X) (I : Zone) (L : Layout (I.atW X) κ) {ε : ℝ}
    (defect : L.defect (len C) ≤ ε)
    (cells : ∀ s, L.Carves (len C) ((r.cells I).part s) ε)
    (F : ∀ i ≤ p.mesh, L.Carves (len C) (r.F I i) ε)
    (G : ∀ i ≤ p.mesh, L.Carves (len C) (r.G I i) ε)
    (budget : Fintype.card r.Idx * (10 * ε) ≤ p.γ * len C (I.atW X)) :
    r.wind.Trim I L := by
  have carve (j : r.Idx) : L.Carves (len C) ((r.wind.split I).block j) (9 * ε) := by
    change L.Carves _ ((r.split I).block j) _
    rw [block]
    exact (((F _ j.2.isLt).inf (cells _)).inf
      ((G _ j.2.isLt.le).sup ((F _ j.2.isLt.le).inf (cells _)))).mono (by linarith)
  choose A stable dist using carve
  refine ⟨A, stable, le_trans ?_ budget⟩
  simpa using! Finset.sum_le_sum (s := Finset.univ) (g := fun _ => 10 * ε)
    (fun j _ => (add_le_add defect (dist j)).trans (by linarith))

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage.Rig

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena.Wind

open scoped Ac

variable {C : Ac} [Abel C] [Measured C]

/-- Still wind. -/
@[no_expose] def calm (p : Pace) (X : Win C) : Wind p X where
  Idx := Unit
  active := Set.univ
  jump _ := 0
  jump_le _ := Nat.zero_le _
  split I := .single (I.atW X) ()
  cut {I J} _ := by
    intro s x y h
    classical
    rw [Split.proj_single, Split.proj_single]
    split
    · simpa using h
    · simp
  enough I := by simpa using mul_nonneg p.nonneg ((len C).nonneg (I.atW X))

theorem still_calm (p : Pace) (X : Win C) : (calm p X).Still := ⟨rfl, fun _ => rfl⟩

theorem trim_calm (p : Pace) (X : Win C) {κ : Type} (I : Zone) (L : Layout (I.atW X) κ)
    (budget : 2 * L.defect (len C) ≤ p.γ * len C (I.atW X)) :
    (calm p X).Trim I L := by
  refine ⟨fun _ => ⊤, fun _ => L.split.stable_top, le_trans ?_ budget⟩
  change (∑ i : Unit, (_ + (len C).sbDist _ ((Split.single _ ()).block i))) ≤ _
  classical
  simp [Split.block, Split.part_single, (len C).sbDist_of_le le_top, two_mul]
  rw [← sub_le_iff_le_add]
  exact (sub_le_sub_left (L.pack.rank_le_range (len C)) _).trans (L.pack.tgt_le_defect (len C))

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena.Wind
