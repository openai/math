module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar.Energy
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Frame.Pockets
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.BiproConcrete
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators

/-! # Capacity is modular and bounds pocket increments -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar

open scoped Ac
variable {E : Ac.{0}} [Abel E] {T : E} {J : Type} [Fintype J]
  {F : Frame T J} (v : F.Valid)
include v

lemma cap_mono : Monotone fun s => (F.off s).ker :=
  fun s t h x hx => (v.off_zero x t).mpr fun j hj => (v.off_zero x s).mp hx j (fun hj' => hj (h hj'))

lemma cap_inter (s t : Set J) :
    (F.off (s ∩ t)).ker = (F.off s).ker ⊓ (F.off t).ker := by
  refine le_antisymm (le_inf (cap_mono v Set.inter_subset_left)
    (cap_mono v Set.inter_subset_right)) ?_
  rintro x ⟨hs,ht⟩
  refine (v.off_zero ..).mpr fun j hj => ?_
  by_cases h : j ∈ s
  · exact (v.off_zero x t).mp ht j (fun h' => hj ⟨h,h'⟩)
  · exact (v.off_zero x s).mp hs j h

lemma pocket_inter (s t : Set J) :
    F.pocket (s ∩ t) = F.pocket s ⊓ F.pocket t := by
  unfold Frame.pocket
  rw [Mor.ker_seq, Mor.ker_seq, Mor.ker_seq, cap_inter v, Mor.pull_inf, v.monic.push_inf]

lemma cap_union (s t : Set J) :
    (F.off (s ∪ t)).ker = (F.off s).ker ⊔ (F.off t).ker := by
  refine le_antisymm ?_ (sup_le (cap_mono v Set.subset_union_left)
    (cap_mono v Set.subset_union_right))
  intro x hx
  refine ⟨_,(v.off_zero ..).mpr ?_, F.off s x, (v.off_zero ..).mpr ?_, sub_add_cancel x _⟩
  · intro j hj; rw [Mor.map_sub, ← Mor.seq_apply, v.off_e s hj, sub_self]
  · intro j hj
    rw [← Mor.seq_apply]
    by_cases h : j ∈ s
    · have : F.off s ≫ₐ F.e j = 0 := by
        rw [Frame.off, Mor.sum_seq]
        exact Finset.sum_eq_zero fun i hi => v.diff (by rintro rfl; simp [h] at hi)
      rw [this, Mor.zero_apply]
    · rw [v.off_e s h]
      exact (v.off_zero x _).mp hx j (by simp [h, hj])

lemma capacity (r : Length E ℝ) :
    Budget (fun s => r.sb (F.off s).ker) (fun s => r.sb (F.pocket s)) where
  mod s t := by rw [cap_union v, cap_inter v, r.modular]
  mono := r.sb_mono.comp v.pocket_mono
  diff {s t} h := by
    unfold Frame.pocket
    rw [r.sb_push_monic v.monic, r.sb_push_monic v.monic, Mor.ker_seq, Mor.ker_seq,
      r.sb_pull, r.sb_pull]
    have h' := r.sb_mono (sup_le_sup_right (cap_mono v h) F.h.range)
    linarith [r.modular (F.off s).ker F.h.range, r.modular (F.off t).ker F.h.range]

lemma flag_inter {s t : Set (Label J)} (hs : ⊤ ∈ s → s = Set.univ)
    (ht : ⊤ ∈ t → t = Set.univ) :
    F.flag (s ∩ t) = F.flag s ⊓ F.flag t := by
  by_cases h : ⊤ ∈ s
  · rw [hs h, Set.univ_inter]; simp [Frame.flag]
  by_cases k : ⊤ ∈ t
  · rw [ht k, Set.inter_univ]; simp [Frame.flag]
  by_cases b : ⊥ ∈ s
  · by_cases c : ⊥ ∈ t
    · simp [Frame.flag, h, k, b, c, pocket_inter v]
    · simp [Frame.flag, k, c]
  · simp [Frame.flag, h, b]

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar

end

/-! # Adding singleton outer buckets for bottom and top -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar

open scoped Ac
open Frame

variable {J B : Type}

def bins (p : J → B) : Label J → Label B := WithTop.map (WithBot.map p)

lemma card_bins [Fintype B] : Fintype.card (Label B) = Fintype.card B + 2 := by
  change Fintype.card (Option (Option B)) = _
  simp [Nat.add_assoc]

variable [LinearOrder B] (p : J → B)

lemma bins_order [Fintype J] : ∃ _ : LinearOrder J, Monotone (bins p) := by
  let f (j : J) := toLex (p j, Fintype.equivFin J j)
  have hf : Function.Injective f :=
    fun _ _ h => (Fintype.equivFin J).injective (congrArg (fun z => (ofLex z).2) h)
  let := LinearOrder.lift' f hf
  refine ⟨inferInstance, WithTop.monotone_map_iff.mpr (WithBot.monotone_map_iff.mpr ?_)⟩
  intro j k hj
  exact Prod.Lex.monotone_fst (f j) (f k) hj

set_option backward.isDefEq.respectTransparency.types false in
omit [LinearOrder B] in
lemma bins_top (j : Label J) : bins p j = ⊤ ↔ j = ⊤ := by
  cases j <;> simp [bins]

omit [LinearOrder B] in
lemma bins_bot (j : Label J) : bins p j = ⊥ ↔ j = ⊥ := by
  suffices ∀ x, Option.map (Option.map p) x = some none ↔ x = some none from this j
  rintro (_|_|k) <;> simp

private lemma bins_clean (b : Label B) (s : Set (Label J)) (h : pre (bins p) b ⊆ s)
    (k : s ⊆ upto (bins p) b) (hs : ⊤ ∈ s) : s = Set.univ := by
  obtain rfl : b = ⊤ := top_unique (k hs)
  refine Set.eq_univ_of_forall (fun j => ?_)
  by_cases hj : j = ⊤
  · exact hj.symm ▸ hs
  · exact h (lt_top_iff_ne_top.mpr (mt (bins_top p _).mp hj))

lemma slice_thin (d : J → Bool) (b : B) (c a : Bool)
    (hb : ∀ j, p j = b → d j = a) :
    slice p b d c = if a = c then upto p b else pre p b := by
  split
  · subst c
    refine Set.Subset.antisymm (slice_hi ..) (fun j h => ?_)
    rcases lt_or_eq_of_le h with hj|hj
    · exact .inl hj
    · exact .inr ⟨hj,hb j hj⟩
  · rename_i h
    refine Set.Subset.antisymm ?_ (slice_lo ..)
    rintro j (hj|⟨hj,hd⟩)
    · exact hj
    · exact (h ((hb j hj).symm.trans hd)).elim

lemma gap_thin (d : J → Bool) (b : B) (a : Bool)
    (hb : ∀ j, p j = b → d j = a) (y : Set J → ℝ) :
    gap p y d b = 0 := by
  rw [gap, slice_thin p d b _ a hb, slice_thin p d b _ a hb]
  cases a <;> simp

variable {E : Ac.{0}} [Abel E] {T : E} [Fintype J] (F : Frame T J)

lemma bins_inter {F : Frame T J} (v : F.Valid) (b : Label B) {s t}
    (h : pre (bins p) b ⊆ s) (k : s ⊆ upto (bins p) b)
    (l : pre (bins p) b ⊆ t) (m : t ⊆ upto (bins p) b) :
    F.flag (s ∩ t) = F.flag s ⊓ F.flag t :=
  flag_inter v (bins_clean p b s h k) (bins_clean p b t l m)

lemma flag_upto {b : Label B} (hb : b ≠ ⊤) :
    F.flag (upto (bins p) b) = F.pocket (p ⁻¹' {k | label k ≤ b}) := by
  rw [flag, ite_eq_right (by exact show ¬ (⊤ ≤ b) from fun h => hb (top_unique h)),
    ite_eq_left (by exact show ⊥ ≤ b from bot_le)]
  rfl

lemma flag_pre (b : B) :
    F.flag (pre (bins p) (label b)) = F.pocket (pre p b) := by
  rw [flag, ite_eq_right (by exact show ¬ ⊤ < label b from not_top_lt),
    ite_eq_left (by exact show ⊥ < label b from Frame.label_pos _)]
  congr 1
  ext
  exact WithTop.coe_lt_coe.trans WithBot.coe_lt_coe

lemma flag_slice (b : B) (d : Label J → Bool) (c : Bool) :
    F.flag (slice (bins p) (label b) d c) = F.pocket (slice p b (d ∘ label) c) := by
  have hn : ⊤ ∉ slice (bins p) (label b) d c :=
    fun h => (WithTop.coe_lt_top _).not_ge (slice_hi _ _ _ _ h)
  rw [flag, ite_eq_right (by exact hn), ite_eq_left (by exact .inl (Frame.label_pos _))]
  congr 1
  ext j
  change (label (p j) < label b ∨ label (p j) = label b ∧ _) ↔ _
  simp [label, slice]

lemma sum_gap_bins [Fintype B] (r : Length E ℝ) (d : Label J → Bool) :
    ∑ b, gap (bins p) (fun s => r.sb (F.flag s)) d b =
    ∑ b, gap p (fun s => r.sb (F.pocket s)) (d ∘ label) b := by
  have split (f : Label B → ℝ) :
      ∑ b, f b = f ⊤ + (f ⊥ + ∑ b, f (label b)) :=
    (Fintype.sum_option (α := Option B) f).trans (congrArg _ (Fintype.sum_option _))
  rw [split, gap_thin _ d ⊤ (d ⊤) (fun _ h => congrArg _ ((bins_top ..).mp h)),
    gap_thin _ d ⊥ (d ⊥) (fun _ h => congrArg _ ((bins_bot ..).mp h)), zero_add, zero_add]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he : p ⁻¹' {k | label k ≤ label b} = upto p b := by
    ext; exact WithTop.coe_le_coe.trans WithBot.coe_le_coe
  simp only [gap, flag_upto p F (b := label b) (by simp [label]), flag_pre, flag_slice, he]

omit [Fintype J] in
@[elab_as_elim]
lemma cases_label {P : Label J → Prop} (bot : P ⊥) (top : P ⊤) (mid : ∀ j, P (label j))
    (l : Label J) : P l := by
  rcases l with (_|_|j)
  · exact top
  · exact bot
  · exact mid j

open Recording

def guards (H : Set (J → Bool)) : Set (Label J → Bool) := {d | d ∘ label ∈ H}

omit [Fintype J] in
lemma guards_code {H : Set (J → Bool)} (h : IsCode H) : IsCode (guards H) where
  zero := h.zero
  xor_mem _ hf _ hg := h.xor_mem _ hf _ hg
  sep a b he := by
    let extend (bot top : Bool) (d : J → Bool) : Label J → Bool :=
      (Option.elim · top (Option.elim · bot d))
    have test (bot top : Bool) (d) (hd : d ∈ H) := he (extend bot top d) hd
    have hb := test true false _ h.zero
    have ht := test false true _ h.zero
    cases a using cases_label <;> cases b using cases_label <;> try rfl
    all_goals first | exact Bool.noConfusion hb | exact Bool.noConfusion ht | skip
    exact congrArg _ (h.sep _ _ (test false false))

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar
