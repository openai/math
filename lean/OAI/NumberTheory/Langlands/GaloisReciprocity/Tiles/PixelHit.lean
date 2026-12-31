module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pressure
import OAI.NumberTheory.Langlands.GaloisReciprocity.PaneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.LensLaw.RightOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Pixel product rule for hits
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
open Logic.Langlands.Pulse

section
variable {L : Mill} {X Y : Shape L.K} {A : Alphabet} {d : Shot}
  (hw : L.Works) (h : d.On X Y)
  (p : Pixel X) (q : Pixel Y)
  (x : p.pane → L.S.Flag A) (y : q.pane → L.S.Flag A)
include hw h

/-- Split hit by pairs of pixels. -/
lemma hit_paint :
    hit d (p.paint L.F x) (q.paint L.F y) =
    ∑ i : p.pane × q.pane, d.area (p.shape i.1) (q.shape i.2) / d.area X Y *
      pairing (x i.1) (y i.2) := by
  let P := d.panes_prod p.partition q.partition
  simp only [hit,Score2.pairing_eq]
  rw [(hw.sound.focus_split h P).pair_eq]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [hw.sound.focus_flag_left,hw.sound.focus_flag_right]
  have l := p.proj_paint hw.sound.toSlotLaw x i.1
  have r := q.proj_paint hw.sound.toSlotLaw y i.2
  unfold Pixel.proj Surface.proj at l r
  rw [l,r,
    Beam.flag_play,Beam.flag_play,Screen.pair_play,
    ← mul_assoc,div_mul_eq_mul_div,hw.sound.mul_lens_rank (P.onPane h i)]

end

lemma exists_le_sum_weight {ι : Type*} [Fintype ι] (w : ι → ℝ) (f : ι → ℝ)
    (nw : ∀ i, 0 ≤ w i) (sum : ∑ i, w i = 1) :
    ∃ i, 0 < w i ∧ f i ≤ ∑ j, w j * f j := by
  have pos : 0 < ∑ i, w i := sum ▸ one_pos
  obtain ⟨i,_,hi⟩ := (Finset.sum_pos_iff_of_nonneg fun i _ => nw i).mp pos
  set a := ∑ j, w j * f j
  by_contra! h
  apply lt_irrefl a
  calc
    a = ∑ j, w j * a := by rw [← Finset.sum_mul,sum,one_mul]
    _ < ∑ j, w j * f j := Finset.sum_lt_sum (fun j _ => by
      rcases (nw j).eq_or_lt with e|e
      · simp [← e]
      exact mul_le_mul_of_nonneg_left (h j e).le e.le)
      ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (h i hi) hi⟩

lemma exists_ge_sum_weight {ι : Type*} [Fintype ι] (w : ι → ℝ) (f : ι → ℝ)
    (nw : ∀ i, 0 ≤ w i) (sum : ∑ i, w i = 1) :
    ∃ i, 0 < w i ∧ (∑ j, w j * f j) ≤ f i := by
  simpa only [mul_neg,Finset.sum_neg_distrib,neg_le_neg_iff] using
    exists_le_sum_weight w (fun i => - f i) nw sum

section
variable {L : Mill} {X Y : Shape L.K} {A : Alphabet} {d : Shot}
  (hw : L.Works)
  (h : d.On X Y) (ha : 0 < d.area X Y)
  (p : Pixel X) (q : Pixel Y)
  (x : p.pane → L.S.Flag A) (y : q.pane → L.S.Flag A)
include hw h ha

lemma exists_le_hit_paint :
    ∃ i j, 0 < d.area (p.shape i) (q.shape j) ∧
      pairing (x i) (y j) ≤ hit d (p.paint L.F x) (q.paint L.F y) := by
  rw [hit_paint hw h]
  obtain ⟨i,hp,h'⟩ := exists_le_sum_weight _
    (fun i => pairing (x i.1) (y i.2))
    (fun _ => div_nonneg (d.area_nonneg ..) ha.le)
    ((d.panes_prod p.partition q.partition).sum_ratio ha)
  exact ⟨i.1,i.2,by simpa using (lt_div_iff₀ ha).mp hp,h'⟩

lemma exists_ge_hit_paint :
    ∃ i j, 0 < d.area (p.shape i) (q.shape j) ∧
      hit d (p.paint L.F x) (q.paint L.F y) ≤ pairing (x i) (y j) := by
  rw [hit_paint hw h]
  obtain ⟨i,hp,h'⟩ := exists_ge_sum_weight _
    (fun i => pairing (x i.1) (y i.2))
    (fun _ => div_nonneg (d.area_nonneg ..) ha.le)
    ((d.panes_prod p.partition q.partition).sum_ratio ha)
  exact ⟨i.1,i.2,by simpa using (lt_div_iff₀ ha).mp hp,h'⟩

end

variable [Scope] [Clock] {L : ∀ [Tick], Mill} {X Y : ∀ [Tick], Shape L.K}
  {A : ∀ [Tick], Alphabet} {d : ∀ [Tick], Shot}
  (hw : Often L.Works) (h : Often (d.On X Y)) (ha : Often (0 < d.area X Y))
  {p : ∀ [Tick], Pixel X} {q : ∀ [Tick], Pixel Y}
  {x : ∀ [Tick], p.pane → L.S.Flag A} {y : ∀ [Tick], q.pane → L.S.Flag A} {a : HR}
include hw h ha


lemma le_ink_hit_paint
    (test : ∀ (i : ∀ [Tick], p.pane) (j : ∀ [Tick], q.pane),
      Often (0 < d.area (p.shape i) (q.shape j)) → a ≤ dot (x i) (y j)) :
    a ≤ ink (hit d (p.paint L.F x) (q.paint L.F y)) := by
  have : Often (∃ i j, 0 < d.area (p.shape i) (q.shape j) ∧
      pairing (x i) (y j) ≤ hit d (p.paint L.F x) (q.paint L.F y)) := by
    pulse [hw,h,ha] with w g a
    exact exists_le_hit_paint w g a p q x y
  obtain ⟨i,h'⟩ := often_exists.mp this
  obtain ⟨j,h'⟩ := often_exists.mp h'
  have t := test i j (by pulse [h'] with e; exact e.1)
  exact t.trans (ink_le (by pulse [h'] with e; exact e.2))

lemma ge_ink_hit_paint
    (test : ∀ (i : ∀ [Tick], p.pane) (j : ∀ [Tick], q.pane),
      Often (0 < d.area (p.shape i) (q.shape j)) → dot (x i) (y j) ≤ a) :
    ink (hit d (p.paint L.F x) (q.paint L.F y)) ≤ a := by
  have : Often (∃ i j, 0 < d.area (p.shape i) (q.shape j) ∧
      hit d (p.paint L.F x) (q.paint L.F y) ≤ pairing (x i) (y j)) := by
    pulse [hw,h,ha] with w g a
    exact exists_ge_hit_paint w g a p q x y
  obtain ⟨i,h'⟩ := often_exists.mp this
  obtain ⟨j,h'⟩ := often_exists.mp h'
  have t := test i j (by pulse [h'] with e; exact e.1)
  exact le_trans (ink_le (by pulse [h'] with e; exact e.2)) t

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
