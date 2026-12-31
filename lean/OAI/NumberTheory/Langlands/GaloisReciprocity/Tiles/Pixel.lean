module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotLaw
import OAI.NumberTheory.Langlands.FlagOps
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.Paste

/-!
# Pixel partitions for slots

Glues flags from pixels, as well as static readings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

variable {K : Sky} {S : Static} {A : Alphabet}

/-- A pixel partition. -/
structure Pixel (X : Shape K) where
  pane : Type
  [fin : Fintype pane]
  [ne : Nonempty pane]
  shape : pane → Shape K
  partition : X.Partition shape

namespace Pixel

attribute [instance] fin ne

variable {X : Shape K}
variable (p : Pixel X) (F : Surface K S)

/-- Restriction beam. -/
abbrev proj (i : p.pane) : Beam (F.slot X) (F.slot (p.shape i)) :=
  F.proj p.partition i

abbrev wt : p.pane → ℝ := X.weights p.shape

/-- The prescribed pixels. -/
def Displays (x : (F.slot X).Flag A) (y : ∀ i, (F.slot (p.shape i)).Flag A) : Prop :=
  ∀ i, (p.proj F i).flag x = y i

open Classical in
/-- Glue flags by pixel. -/
def fuse (y : ∀ i, (F.slot (p.shape i)).Flag A) : (F.slot X).Flag A :=
  if h : ∃ x, p.Displays F x y then h.choose else 0

/-- Glue static readings by pixel. -/
def paint (y : p.pane → S.Flag A) : (F.slot X).Flag A :=
  p.fuse F (fun i => (F.slot _).play (y i))

variable {F}

/-- Pixel splitting. -/
lemma split (h : F.SlotLaw) :
    Split (F.slot X) (fun i => F.slot (p.shape i)) (p.proj F) p.wt :=
  h.split p.partition

lemma flag_ext (h : F.SlotLaw) {x y : (F.slot X).Flag A}
    (e : ∀ i, (p.proj F i).flag x = (p.proj F i).flag y) : x = y :=
  (p.split h).flag_inj e

lemma proj_fuse (h : F.SlotLaw)
    (y : ∀ i, (F.slot (p.shape i)).Flag A) (i : p.pane) :
    (p.proj F i).flag (p.fuse F y) = y i := by
  have e : ∃ x, p.Displays F x y := ⟨_, (p.split h).flag_paste y⟩
  rw [fuse,dite_eq_left e]
  exact e.choose_spec i

lemma proj_paint (h : F.SlotLaw) (y : p.pane → S.Flag A) (i : p.pane) :
    (p.proj F i).flag (p.paint F y) = (F.slot _).play (y i) :=
  p.proj_fuse h _ i


lemma proj_reduce (h : F.SlotLaw) (x : F.board.Flag A) (i : p.pane) :
    (p.proj F i).flag ((F.reduce X).flag x) = (F.reduce (p.shape i)).flag x := by
  rw [← Beam.flag_comp,
    show (p.proj F i).comp (F.reduce X) = _ from h.crop_reduce _]

lemma proj_exact (h : F.SlotLaw) (i : p.pane) : (p.proj F i).Exact :=
  h.res_exact _

lemma proj_add (h : F.SlotLaw) (x y : (F.slot X).Flag A) (i : p.pane) :
    (p.proj F i).flag (x+y) = (p.proj F i).flag x + (p.proj F i).flag y :=
  (p.proj_exact h i).flag_add x y

variable (h : F.SlotLaw)
include h
variable (x y : p.pane → S.Flag A)

lemma paint_const (z : S.Flag A) : p.paint F (fun _ => z) = (F.slot X).play z := by
  apply p.flag_ext h
  intro i
  rw [p.proj_paint h, Beam.flag_play]

lemma paint_run {B} (f : Port A B) :
    p.paint F (fun i => S.run f (x i)) = (F.slot X).run f (p.paint F x) := by
  apply p.flag_ext h
  intro i
  rw [p.proj_paint h, Beam.flag_run,p.proj_paint h,Screen.play_run]

lemma paint_add :
    p.paint F (fun i => x i + y i) = p.paint F x + p.paint F y := by
  apply p.flag_ext h
  intro i
  rw [p.proj_paint h,p.proj_add h,p.proj_paint h,p.proj_paint h,Screen.play_add]

lemma paint_scale (a : ℝ) :
    p.paint F (fun i => (x i).scale a) = (p.paint F x).scale a := by
  apply p.flag_ext h
  intro i
  rw [p.proj_paint h, Beam.flag_scale, p.proj_paint h, Screen.play_scale]

lemma paint_congr (e : ∀ i, 0 < (p.shape i).mass → x i = y i) :
    p.paint F x = p.paint F y := by
  apply p.flag_ext h
  intro i
  rw [p.proj_paint h,p.proj_paint h]
  rcases (F.slot (p.shape i)).rank_spec with hi|hi
  · exact (Rack.trivial_flag _ _ hi).trans (Rack.trivial_flag _ _ hi).symm
  · rw [e i ((h.slot_rank _).mp hi)]

omit h in
lemma wt_nonneg (i : p.pane) : 0 ≤ p.wt i :=
  div_nonneg (p.shape i).mass_nonneg X.mass_nonneg

omit h in
lemma mass_pos {i : p.pane} (hi : 0 < p.wt i) : 0 < (p.shape i).mass := by
  rcases (p.shape i).mass_nonneg.eq_or_lt with hi'|hi'
  · change 0 < (p.shape i).mass / _ at hi
    rw [← hi',zero_div] at hi
    exact False.elim (lt_irrefl _ hi)
  · exact hi'

lemma wt_mul_rank (i : p.pane) : p.wt i * (F.slot (p.shape i)).rank = p.wt i := by
  rcases (p.wt_nonneg i).eq_or_lt with hi|hi
  · rw [← hi,zero_mul]
  · rw [(h.slot_rank _).mpr (p.mass_pos hi),mul_one]

lemma sum_wt_rank : ∑ i, p.wt i = (F.slot X).rank := by
  rw [(p.split h).rank_eq]
  exact Finset.sum_congr rfl fun i _ => (p.wt_mul_rank h i).symm

lemma sum_wt (hx : 0 < X.mass) : ∑ i, p.wt i = 1 :=
  (p.sum_wt_rank h).trans ((h.slot_rank _).mpr hx)

end Pixel

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
