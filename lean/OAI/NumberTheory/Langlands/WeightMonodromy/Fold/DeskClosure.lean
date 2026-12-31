module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Project
public import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Digit arms: ranks and projection inequalities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Desk

open Thick
open scoped Ac

variable {V : Type} {n : V → ℝ} {R : AR n} (d : Desk R)

variable {X Y Z : plan.rows}

def arm (f : Mor X Y) : Sb (R.gen (d.row Y)) :=
  (R.gen.map (d.row.map f)).push ⊤

lemma arm_seq (f : Mor X Y) (g : Mor Y Z) :
    d.arm (f ≫ₐ g) = (R.gen.map (d.row.map g)).push (d.arm f) := by
  unfold arm
  rw [AF.map_seq, AF.map_seq, Mor.seq_push]

lemma arm_seq_le (f : Mor X Y) (g : Mor Y Z) : d.arm (f ≫ₐ g) ≤ d.arm g := by
  rw [arm_seq]
  exact Mor.push_mono _ le_top

lemma arm_id (X : plan.rows) : d.arm (aid X) = ⊤ := by simp [arm]

lemma arm_eq_top {f : Mor X Y} (h : ∃ g, g ≫ₐ f = aid _) : d.arm f = ⊤ := by
  obtain ⟨g, hg⟩ := h
  exact top_unique (by simpa only [hg, arm_id] using d.arm_seq_le g f)

lemma arm_seq_of_section {f : Mor X Y} (h : ∃ g, g ≫ₐ f = aid _) (g : Mor Y Z) :
    d.arm (f ≫ₐ g) = d.arm g := by rw [arm_seq, d.arm_eq_top h]; rfl

lemma arm_len {f : Mor X Y} (h : ∃ g, f ≫ₐ g = aid _) :
    (len R.G).sb (d.arm f) = len R.G (R.gen (d.row X)) := by
  obtain ⟨g, hg⟩ := h
  rw [← Length.sb_top]
  refine le_antisymm ((len R.G).sb_push_le _ _) ?_
  change (len R.G).sb (⊤ : Sb (R.gen (d.row X))) ≤ (len R.G).sb (d.arm f)
  rw [← d.arm_id X, ← hg, arm_seq]
  exact Length.sb_push_le ..

variable (K : GField) (p : Nat.Primes) {D D' : ℝ} {δ : Digits}

lemma digit_arm (D) (q w) :
    d.digit K p D q w = d.arm (residue K p D (Thick.tile K q w)) := rfl

lemma mono_digit (D q) : Monotone (d.digit K p D q) := by
  intro v w le
  let a := Thick.tile K q w
  let b := Thick.tile K q v
  have h := tile_ideal_mono K q le
  rw [digit_arm, digit_arm, ← move_residue_one K p D a b
      (fun j => (a.descend b h j).toAddMonoidHom) (a.descend_red b h)]
  exact d.arm_seq_le ..

lemma digit_top (q) {w} (h : D ≤ w) : d.digit K p D q w = ⊤ :=
  d.arm_eq_top (residue_section K p D (Thick.tile K q w) (by
    rw [tile_width]
    exact max_le_max h le_rfl))

variable {d}

lemma Regular.len_tile (hd : d.Regular) (D) :
    len R.G (R.gen (d.tile K p D)) = K.d * max D 0 := by
  rw [Desk.tile, hd, Port.label_row, Port.rate_eq_width, tile_width]

lemma Regular.len_digit (hd : d.Regular) (D q w) :
    (len R.G).sb (d.digit K p D q w) = K.d * max (min D w) 0 := by
  rcases le_total D w with h | h
  · rw [digit_top _ _ _ _ h, Length.sb_top, hd.len_tile, min_eq_left h]
  rw [digit_arm, min_eq_right h]
  exact (d.arm_len (residue_retraction K p D (Thick.tile K q w)
      (by rw [tile_width]; exact max_le_max h le_rfl))).trans (hd.len_tile ..)

variable (d)

lemma proj_digit_arm (h : Cut D D' δ) (q w) :
    (R.gen.map (d.proj K p D D' δ)).push (d.digit K p D q w) =
      d.arm (castDual K p D' (Thick.tile K q w) (fun j => δ.factor j)) := by
  change (R.gen.map (d.row.map (project K p D D' δ))).push
    (d.arm (residue K p D (Thick.tile K q w))) = _
  rw [← arm_seq, residue_project K p h]

lemma proj_digit_away (h : Cut D D' δ) {q} (hq : δ q = 0) (w) :
    (R.gen.map (d.proj K p D D' δ)).push (d.digit K p D q w) = d.digit K p D' q w := by
  rw [proj_digit_arm _ _ _ h, ← scalar_residue]
  exact d.arm_seq_of_section (tile_scalar_section _ _ _ _ (Digits.coprime_factor hq)) _

lemma proj_epic (h : Cut D D' δ) : (R.gen.map (d.proj K p D D' δ)).Epic := by
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset δ.support
  have he := d.proj_digit_away K p h (Finsupp.notMem_support_iff.mp hq) D
  rwa [digit_top _ _ _ _ le_rfl, digit_top _ _ _ _ h.le_width,
    Mor.push_top, ← Mor.epic_iff_range] at he

open NumberField

lemma proj_digit_le (h : Cut D D' δ) (q : Nat.Primes) (w) :
    (R.gen.map (d.proj K p D D' δ)).push (d.digit K p D q w) ≤ d.digit K p D' q (w - δ q) := by
  let b := Thick.tile K q w
  let a := Thick.tile K q (w - δ q)
  let z : ℕ → 𝓞 K := (fun _ => ((q : ℕ) : 𝓞 K)) * (fun j => (δ.factor j : 𝓞 K))
  have hs : ∀ j x, x ∈ a.ideal j → z j * x ∈ b.ideal j := by
    intro j x hx
    have ha : ((tileModulus q (w - δ q) j : ℕ) : 𝓞 K) ∣ x := Ideal.mem_span_singleton.mp hx
    refine Ideal.mem_span_singleton.mpr ?_
    have hm : ((tileModulus q w j : ℕ) : 𝓞 K) ∣
        ((tileModulus q (w - δ q) j : ℕ) : 𝓞 K) * z j := by
      simpa only [z, Pi.mul_apply, Nat.cast_mul] using Nat.cast_dvd_cast (α := 𝓞 K) (tileModulus_dvd_shift δ q w j)
    rw [mul_comm]
    exact hm.trans (mul_dvd_mul_right ha _)
  rw [proj_digit_arm _ _ _ h, digit_arm]
  change d.arm (castDual K p D' b _) ≤ d.arm (residue K p D' a)
  rw [← d.arm_seq_of_section (b.scalar_nat_section q.prop.pos)
      (castDual K p D' b _), scalar_castDual]
  change d.arm (castDual K p D' b z) ≤ _
  rw [← move_residue K p D' a b _ z (a.shift_red b z hs)]
  exact d.arm_seq_le ..

variable {d}

lemma Regular.digit_zero (hd : d.Regular) (D q) : d.digit K p D q 0 = ⊥ := by
  apply (len_faithful R.G).sb_eq_zero.mp
  rw [hd.len_digit, max_eq_right (min_le_right ..), mul_zero]

lemma Regular.digit_le_ker (hd : d.Regular) (h : Cut D D' δ) (q) :
    d.digit K p D q (δ q) ≤ (R.gen.map (d.proj K p D D' δ)).ker := by
  rw [← Mor.pull_bot, ← Mor.push_le_iff]
  simpa only [sub_self, hd.digit_zero] using d.proj_digit_le K p h q (δ q)

lemma Regular.len_ker (hd : d.Regular) (h : Cut D D' δ) :
    (len R.G).sb (R.gen.map (d.proj K p D D' δ)).ker = K.d * (D - D') := by
  have he := (len R.G).sb_push_add (R.gen.map (d.proj K p D D' δ)) ⊤
  rw [top_inf_eq, Mor.push_top, (d.proj_epic K p h).range,
    Length.sb_top, Length.sb_top, hd.len_tile, hd.len_tile,
    max_eq_left h.nonneg, max_eq_left h.nonneg_left] at he
  linarith

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Desk

/-!
# Simultaneous digits on a desk

Induct on digit primes, projecting to remove one arm.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Desk

open Thick
open scoped Ac

variable {V : Type} {n : V → ℝ} {R : AR n}

namespace Regular

variable {d : Desk R} (hd : d.Regular) (K : GField) (p : Nat.Primes)
variable {D D' : ℝ} {δ : Digits}

include hd

lemma ker_single {q w} (hw : 0 ≤ w) (le : w ≤ D) :
    (R.gen.map (d.proj K p D (D-w) (.single q w))).ker = d.digit K p D q w := by
  have h : Cut D (D-w) (.single q w) :=
    ⟨by linarith, Finsupp.single_nonneg.mpr hw, by simp⟩
  have h' := hd.digit_le_ker K p h q
  rw [Finsupp.single_eq_same] at h'
  refine ((len_faithful _).sb_eq h' ?_).symm
  rw [hd.len_digit, hd.len_ker _ _ h, min_eq_right le, max_eq_left hw, sub_sub_cancel]

lemma len_fin (hδ : 0 ≤ δ) (s : Finset Nat.Primes) (D : ℝ) :
    (len R.G).sb (s.sup (fun q => d.digit K p D q (δ q))) =
      K.d * max (min D (∑ q ∈ s, δ q)) 0 := by
  induction s using Finset.induction_on generalizing D with
  | empty =>
      rw [Finset.sup_empty, Length.sb_bot, Finset.sum_empty,
        max_eq_right (min_le_right ..), mul_zero]
  | @insert q s hq ih =>
      rw [Finset.sup_insert, Finset.sum_insert hq]
      have hw : 0 ≤ δ q := hδ q
      have hsum : 0 ≤ ∑ r ∈ s, δ r := Finset.sum_nonneg fun r _ => hδ r
      rcases le_total D (δ q) with le | le
      · rw [digit_top _ _ _ _ le, top_sup_eq, Length.sb_top, hd.len_tile,
          min_eq_left (le.trans (le_add_of_nonneg_right hsum))]
      let f := R.gen.map (d.proj K p D (D - δ q) (.single q (δ q)))
      have h : Cut D (D - δ q) (.single q (δ q)) :=
        ⟨by linarith, Finsupp.single_nonneg.mpr hw, by simp⟩
      have hf : f.ker = d.digit K p D q (δ q) := hd.ker_single _ _ hw le
      have hp : f.push (s.sup (fun r => d.digit K p D r (δ r))) =
          s.sup (fun r => d.digit K p (D - δ q) r (δ r)) := by
        apply eq_of_forall_ge_iff
        intro U
        rw [Mor.push_le_iff, Finset.sup_le_iff, Finset.sup_le_iff]
        refine forall_congr' fun r => forall_congr' fun hr => ?_
        have hr' : (Finsupp.single q (δ q)) r = 0 :=
          Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hr hq)
        rw [← Mor.push_le_iff, d.proj_digit_away _ _ h hr']
      rw [← hf, ← (len R.G).sb_push_add f, Mor.push_sup, Mor.push_ker,
        bot_sup_eq, hp, inf_eq_right.mpr le_sup_left, hf, hd.len_digit, ih]
      rw [min_eq_right le, max_eq_left hw,
          max_eq_left (le_min h.nonneg hsum),
          max_eq_left (le_min h.nonneg_left (add_nonneg hw hsum))]
      rw [add_comm, ← mul_add, add_min, add_sub_cancel]

lemma len_digits (hδ : 0 ≤ δ) (D) :
    (len R.G).sb (d.digits K p D δ) = K.d * max (min D δ.total) 0 :=
  hd.len_fin K p hδ _ _

lemma proj_ker (h : Cut D D' δ) (e : D' + δ.total = D) :
    (R.gen.map (d.proj K p D D' δ)).ker = d.digits K p D δ := by
  symm
  apply (len_faithful R.G).sb_eq (Finset.sup_le fun q _ => hd.digit_le_ker K p h q)
  change (len R.G).sb (d.digits K p D δ) = _
  rw [hd.len_ker K p h, hd.len_digits K p h.widths, ← e,
    min_eq_right (le_add_of_nonneg_left h.nonneg),
    max_eq_left (Digits.total_nonneg h.widths), add_sub_cancel_left]

lemma digit_le_digits (D) (δ : Digits) (q) :
    d.digit K p D q (δ q) ≤ d.digits K p D δ := by
  by_cases h : q ∈ δ.support
  · exact Finset.le_sup (f := fun r => d.digit K p D r (δ r)) h
  rw [Finsupp.notMem_support_iff.mp h, hd.digit_zero]
  exact bot_le

lemma mono_digits (D) : Monotone (d.digits K p D) :=
  fun _ _ le => Finset.sup_le fun q _ =>
    (d.mono_digit K p D q (le q)).trans (hd.digit_le_digits ..)

lemma digits_sup_single (D) (hδ : 0 ≤ δ) (q : Nat.Primes) (w) :
    d.digits K p D (δ ⊔ Finsupp.single q w) =
      d.digits K p D δ ⊔ d.digit K p D q w := by
  apply le_antisymm
  · refine Finset.sup_le fun r _ => ?_
    rw [Finsupp.sup_apply]
    by_cases e : r = q
    · subst r
      rw [Finsupp.single_eq_same]
      rcases max_choice (δ q) w with he | he
      · rw [he]
        exact le_sup_of_le_left (hd.digit_le_digits ..)
      rw [he]
      exact le_sup_right
    rw [Finsupp.single_eq_of_ne e, max_eq_left (show 0 ≤ δ r from hδ r)]
    exact le_sup_of_le_left (hd.digit_le_digits ..)
  · refine sup_le (hd.mono_digits _ _ _ le_sup_left) ?_
    refine le_trans ?_ (hd.digit_le_digits _ _ _ _ q)
    rw [Finsupp.sup_apply, Finsupp.single_eq_same]
    exact d.mono_digit K p D q le_sup_right

lemma proj_digit_exact (h : Cut D D' δ) (e : D' + δ.total = D) (q w) :
    (R.gen.map (d.proj K p D D' δ)).push (d.digit K p D q w) =
      d.digit K p D' q (w - δ q) := by
  apply (len_faithful R.G).sb_eq (d.proj_digit_le K p h q w)
  let f := R.gen.map (d.proj K p D D' δ)
  have hplus : 0 ≤ δ ⊔ Finsupp.single q w := h.widths.trans le_sup_left
  have hl := (len R.G).sb_push_add f (f.ker ⊔ d.digit K p D q w)
  rw [Mor.push_sup, Mor.push_ker, bot_sup_eq, inf_eq_right.mpr le_sup_left] at hl
  conv_rhs at hl =>
    rw [hd.proj_ker _ _ h e, ← hd.digits_sup_single _ _ _ h.widths, hd.len_digits _ _ hplus,
        max_eq_left (le_min h.nonneg_left (Digits.total_nonneg hplus)),
        Digits.total_sup_single h.widths]
  rw [hd.len_ker _ _ h] at hl
  have he : min D (δ.total + max (w - δ q) 0) =
      (D - D') + max (min D' (w - δ q)) 0 := by
    rw [← e, add_sub_cancel_left, add_comm D', ← add_min,
        min_max_distrib_left, min_eq_right h.nonneg]
  rw [he, mul_add, add_comm (_ * (D - D')), add_left_inj] at hl
  rw [hd.len_digit]
  exact hl

lemma proj_digit (h : Cut D D' δ) (q w) :
    (R.gen.map (d.proj K p D D' δ)).push (d.digit K p D q w) =
      d.digit K p D' q (w - δ q) := by
  let W := D' + δ.total
  have he : Cut W D' δ := .exact h.nonneg h.widths
  have hh : Cut D W 0 := .zero he.nonneg_left h.le
  have ep : d.proj K p D D' δ = d.proj K p D W 0 ≫ₐ d.proj K p W D' δ := by
    unfold proj
    rw [← AF.map_seq, project_zero_project K p he]
  rw [ep, AF.map_seq, Mor.seq_push,
      d.proj_digit_away _ _ hh (q := q) rfl, hd.proj_digit_exact _ _ he rfl]

lemma digitsLaw : d.DigitsLaw K p where
  len_tile := hd.len_tile K p
  len_digit := hd.len_digit K p
  len_digits D _ h := hd.len_digits K p h D
  mono_digit := d.mono_digit K p
  proj_epic := d.proj_epic K p
  proj_digit := hd.proj_digit K p
  proj_ker := hd.proj_ker K p

end Regular
end OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Desk

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold

theorem deskResults : DeskResults where
  law h := ⟨h, h.digitsLaw⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold
