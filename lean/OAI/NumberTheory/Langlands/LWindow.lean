module

public import OAI.NumberTheory.Langlands.LForm.LShift
import OAI.NumberTheory.Langlands.Length.WinLength
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Window defects of comparable forms

Including a useful finite-width inequality: the sum of two consecutive
defects is bounded by the composite defect at the sum of the widths.
It gives the additivity of total defect directly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

section

variable {C : Ac} [Abel C]

theorem Length.rk_split {X Y Z U V : C} (ℓ : Length C ℝ) (f : Mor X Y)
    (g : Mor Y Z) {i : Mor U Y} {p : Mor Y V} (h : ExactA i p) :
    ℓ.rk (f ≫ₐ g) ≤ ℓ.rk (f ≫ₐ p) + ℓ.rk (i ≫ₐ g) := by
  let S := f.range ⊓ p.ker
  have hs : S ≤ i.range := fun _ hx => (h _).mp hx.2
  have h1 : ℓ.sb (g.push S) ≤ ℓ.rk (i ≫ₐ g) := by
    rw [Length.rk, Mor.range_seq]
    exact ℓ.sb_mono (g.push_mono hs)
  have h2 : ℓ.sb (S ⊓ g.ker) ≤ ℓ.sb (f.range ⊓ g.ker) :=
    ℓ.sb_mono (inf_le_inf inf_le_left le_rfl)
  linarith only [ℓ.rk_seq_add f g, ℓ.rk_seq_add f p, ℓ.sb_push_add g S, h1,h2]

variable [Tau C] {A B D : FB C} {s t : ℝ}

theorem short_up_down (B : FB C) {d : ℝ} (hs : s ≤ d) (ht : t ≤ d) (h : s+t=d) :
    ShortExactA (up B ht) (down B hs) where
  monic := monic_up _ _
  epic := epic_down _ _
  exact x := by
    have k : d - s = t := by linarith
    rw [← exact_up_tau B ht x, ← (monic_up B hs).eq_iff, Mor.map_zero, ← Mor.seq_apply,
      down_up, k]

theorem Length.rk_split_win (ℓ : Length C ℝ) (f : Mor A B) (g : Mor B D)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ℓ.rk ((win (s+t)).map (f ≫ₐ g)) ≤ ℓ.rk ((win s).map f) + ℓ.rk ((win t).map g) := by
  rw [AF.map_seq]
  apply (ℓ.rk_split _ _
    (short_up_down B (le_add_of_nonneg_right ht) (le_add_of_nonneg_left hs) rfl).exact).trans
  rw [← down_nat, up_nat]
  exact add_le_add (ℓ.rk_seq_le_right ..) (ℓ.rk_seq_le_left ..)

end

namespace LForm
universe u
variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C} {A B D : FB C}

variable {L : LForm P} {M : LForm Q}

theorem Chart.win_len (a : L.Chart A) (d : ℝ) :
    len C (win d A) = max d 0 * len (FG C) P := by
  rw [Length.win_eq, ← len_gen, (len (FG C)).iso a.iso]

theorem Integral.lift_seq_of {N : LForm R} {f : Mor P Q} {g : Mor Q R} {k : Mor P R}
    (hf : L.Integral M f) (hg : M.Integral N g) (hk : L.Integral N k)
    (a : L.Chart A) (b : M.Chart B) (c : N.Chart D) (h : f ≫ₐ g = k) :
    hf.lift a b ≫ₐ hg.lift b c = hk.lift a c := by
  subst k
  exact (Integral.lift_seq a b c hf hg).symm

theorem Integral.lift_square {P' Q' : FG C} {L' : LForm P'} {M' : LForm Q'}
    {u : Mor P Q} {v : Mor Q Q'} {f : Mor P P'} {g : Mor P' Q'} {A' B' : FB C}
    (hu : L.Integral M u) (hv : M.Integral M' v) (hf : L.Integral L' f) (hg : L'.Integral M' g)
    (a : L.Chart A) (b : M.Chart B) (a' : L'.Chart A') (b' : M'.Chart B')
    (h : u ≫ₐ v = f ≫ₐ g) :
    hu.lift a b ≫ₐ hv.lift b b' = hf.lift a a' ≫ₐ hg.lift a' b' := by
  rw [hu.lift_seq_of hv (hf.seq hg) _ _ _ h,
    hf.lift_seq_of hg (hf.seq hg) _ _ _ rfl]

/-- Kernel length of a window arrow. -/
def Integral.loss {f : Mor P Q} (h : L.Integral M f) (d : ℝ) : ℝ :=
  (len C).sb ((win d).map (h.lift L.chart M.chart)).ker

namespace Integral
variable {f : Mor P Q} (h : L.Integral M f)

theorem loss_nonneg (d : ℝ) : 0 ≤ h.loss d := (len C).sb_nonneg _

theorem loss_add_rk (a : L.Chart A) (b : M.Chart B) (d : ℝ) :
    h.loss d + (len C).rk ((win d).map (h.lift a b)) = max d 0 * len (FG C) P := by
  let p := (win d).iso (a.bridge L.chart)
  let q := (win d).iso (b.bridge M.chart)
  have e : (win d).map (h.lift a b) ≫ₐ q.hom =
      p.hom ≫ₐ (win d).map (h.lift L.chart M.chart) := by
    change _ ≫ₐ (win d).map _ = (win d).map _ ≫ₐ _
    rw [← AF.map_seq, ← AF.map_seq, h.lift_bridge]
  rw [← (len C).rk_seq_monic _ q.hom_monic, e, (len C).rk_epic_seq p.hom_epic,
    loss, (len C).ker_add_rk, L.chart.win_len]

theorem loss_eq (a : L.Chart A) (b : M.Chart B) (d : ℝ) :
    h.loss d = (len C).sb ((win d).map (h.lift a b)).ker := by
  have e := loss_add_rk h a b d
  rw [← a.win_len, ← (len C).ker_add_rk ((win d).map (h.lift a b))] at e
  exact add_right_cancel e

theorem loss_le (d : ℝ) : h.loss d ≤ max d 0 * len (FG C) P := by
  rw [← h.loss_add_rk L.chart M.chart]
  exact le_add_of_nonneg_right ((len C).rk_nonneg _)

theorem loss_of_nonpos {d : ℝ} (hd : d ≤ 0) : h.loss d = 0 := by
  refine le_antisymm ?_ (loss_nonneg ..)
  simpa [max_eq_right hd] using h.loss_le d

end Integral

section Ordered
variable {L M N : LForm P} (h : L ≤ M) (k : M ≤ N)

abbrev leMap (a : L.Chart A) (b : M.Chart B) (h : L ≤ M) : Mor A B :=
  ((le_iff _ _).mp h).lift a b

def defect (h : L ≤ M) : ℝ → ℝ :=
  ((le_iff _ _).mp h).loss

theorem defect_add_rk (a : L.Chart A) (b : M.Chart B) (d : ℝ) :
    defect h d + (len C).rk ((win d).map (leMap a b h)) = max d 0 * len (FG C) P :=
  Integral.loss_add_rk ..

theorem defect_nonneg (d : ℝ) : 0 ≤ defect h d := Integral.loss_nonneg ..

theorem defect_of_nonpos {d : ℝ} (hd : d ≤ 0) : defect h d = 0 :=
  Integral.loss_of_nonpos _ hd

theorem leMap_trans (a : L.Chart A) (b : M.Chart B) (c : N.Chart D) :
    leMap a b h ≫ₐ leMap b c k = leMap a c (h.trans k) :=
  Integral.lift_seq_of _ _ _ a b c (by simp)

@[simp] theorem defect_refl (L : LForm P) (d : ℝ) : defect (le_refl L) d = 0 := by
  have a := defect_add_rk (le_refl L) L.chart L.chart d
  simpa [leMap, L.chart.win_len] using a

theorem defect_trans (d : ℝ) :
    defect h d ≤ defect (h.trans k) d ∧ defect k d ≤ defect (h.trans k) d ∧
    defect (h.trans k) d ≤ defect h d + defect k d := by
  have a := defect_add_rk h L.chart M.chart d
  have b := defect_add_rk k M.chart N.chart d
  have c := defect_add_rk (h.trans k) L.chart N.chart d
  rw [← leMap_trans h k _ M.chart, AF.map_seq] at c
  generalize (win d).map (leMap L.chart M.chart h) = f at *
  generalize (win d).map (leMap M.chart N.chart k) = g at *
  exact ⟨by linarith [(len C).rk_seq_le_left f g], by linarith [(len C).rk_seq_le_right f g],
    by linarith [(len C).le_rk_seq_add f g, M.chart.win_len d]⟩

theorem defect_trans_ge {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    defect h s + defect k t ≤ defect (h.trans k) (s+t) := by
  have a := defect_add_rk h L.chart M.chart s
  have b := defect_add_rk k M.chart N.chart t
  have c := defect_add_rk (h.trans k) L.chart N.chart (s+t)
  have e := (len C).rk_split_win (leMap L.chart M.chart h) (leMap M.chart N.chart k) hs ht
  rw [leMap_trans] at e
  rw [max_eq_left hs] at a
  rw [max_eq_left ht] at b
  rw [max_eq_left (add_nonneg hs ht), add_mul] at c
  linarith

theorem defect_mono : Monotone (defect h) := by
  intro s t hst
  rcases le_total s 0 with hs|hs
  · rw [defect_of_nonpos _ hs]; exact defect_nonneg ..
  · simpa using defect_trans_ge h (le_refl M) hs (sub_nonneg.mpr hst)

theorem eq_of_defect_zero (he : ∀ d, defect h d = 0) : L = M := by
  have hepi : (leMap L.chart M.chart h).StrictEpi := by
    intro d
    apply (len_faithful C).epic_of_rk
    have r := defect_add_rk h L.chart M.chart d
    rw [he, zero_add] at r
    rw [M.chart.win_len, r]
  have q := proj_of_strictEpi L.chart M.chart (aid P) hepi (Integral.gen_lift ..)
  refine le_antisymm h ((le_iff _ _).mpr ?_)
  rw [q L (aid P), Mor.aid_seq]; exact integral_aid L

theorem defect_reframe (e : IsoA P Q) (d : ℝ) :
    defect ((reframe_le_reframe_iff L M e).mpr h) d = defect h d := by
  let k := (reframe_le_reframe_iff L M e).mpr h
  have w : leMap (L.chart.reframe e) (M.chart.reframe e) k = leMap L.chart M.chart h := by
    unfold leMap
    rw [Integral.lift_eq]
    change _ ≫ₐ M.chart.iso.hom ≫ₐ e.hom = (L.chart.iso.hom ≫ₐ e.hom) ≫ₐ _
    rw [← Mor.seq_assoc, Integral.gen_lift]; simp
  unfold defect
  rw [Integral.loss_eq _ (L.chart.reframe e) (M.chart.reframe e),
    Integral.loss_eq _ L.chart M.chart]
  exact congrArg (fun u => (len C).sb ((win d).map u).ker) w

end Ordered
end LForm
end OAI.NumberTheory.Langlands
