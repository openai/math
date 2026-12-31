module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Temperature
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pressure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelHit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Station
import OAI.NumberTheory.Langlands.GaloisReciprocity.PaneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
import OAI.NumberTheory.Langlands.FlagOps

/-! Finite lens estimates for Sweep. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil

open ArithmeticGeometry.Langlands.Pack Real
open scoped Fin.CommRing

variable {L : Mill} {X Y : Shape L.K} {d : Shot}
    (hw : L.Works) (h : d.On X Y) (hp : 0 < d.area X Y)
    (p : Pixel X) (q : Pixel Y)

include hw h hp in
lemma through_lens {A : Alphabet} (x z : p.pane → L.S.Flag A) (y : q.pane → L.S.Flag A)
    {r : ℝ} (bound : ∀ i j, 0 < d.area (p.shape i) (q.shape j) →
      dist (x i + y j) (z i) ^ 2 ≤ r) :
    dist ((L.F.left d X Y).flag (p.paint L.F x) + (L.F.right d X Y).flag (q.paint L.F y))
      ((L.F.left d X Y).flag (p.paint L.F z)) ^ 2 ≤ r := by
  let panels := d.panes_prod p.partition q.partition
  have sp := hw.sound.focus_split h panels
  rw [sp.dist_sq_eq]
  suffices ∀ w : p.pane × q.pane → ℝ, (∀ i, 0 < d.area (p.shape i.1) (q.shape i.2) → w i ≤ r) →
      ∑ i, d.area (p.shape i.1) (q.shape i.2) / d.area X Y * w i ≤ r by
    apply this
    intro i a
    rw [(sp.exact i).flag_add, hw.sound.focus_flag_left, hw.sound.focus_flag_right,
      hw.sound.focus_flag_left]
    have lx := p.proj_paint hw.sound.toSlotLaw x i.1
    have lz := p.proj_paint hw.sound.toSlotLaw z i.1
    have ry := q.proj_paint hw.sound.toSlotLaw y i.2
    unfold Pixel.proj Surface.proj at lx lz ry
    rw [lx, lz, ry, Beam.flag_play, Beam.flag_play, Beam.flag_play,
      ← Screen.play_add, Screen.dist_play,
      (hw.sound.lens_rank (panels.onPane h i)).mpr a, one_mul]
    exact bound _ _ a
  intro w H
  obtain ⟨i,pos,ge⟩ := exists_ge_sum_weight _ w
    (fun _ => div_nonneg (d.area_nonneg ..) hp.le) (panels.sum_ratio hp)
  exact ge.trans (H i (by simpa using (lt_div_iff₀ hp).mp pos))

variable {K : Type} [NormedField K] {a : Pad K} [NeZero a.radix]
    {Core : Alphabet} {C : Climate L.S} (hc : C.Valid) (ha : a.Valid)

omit [NormedField K] in
def out (c : Climate L.S) (v : p.pane → Port (Word a) Core) (k : ℕ) :=
  p.paint L.F (fun i => low c (v i) k)

omit [NormedField K] in
def ask (c : Climate L.S) (f : q.pane → Phase a Core) :=
  q.paint L.F (fun j => high c (f j))

include hw h hp hc ha
variable [EN.PredictionResults] (v : p.pane → Port (Word a) Core)
    (f : q.pane → Phase a Core)

lemma hit_worst (k : ℕ) : -(1 / a.layers : ℝ) ≤ hit d (out p C v k) (ask q C f) := by
  obtain ⟨i,j,_,le⟩ := exists_le_hit_paint hw h hp p q
    (fun i => low C (v i) k) (fun j => high C (f j))
  exact (worst hc ha ..).trans le

variable {base : PhaseBase K} {s : K} {t : Fin a.digits → K}
    (forw : ∀ i j, 0 < d.area (p.shape i) (q.shape j) → Forwards (v i) (f j) base s t)
include forw

lemma hit_stops {k : ℕ} (read : a.stops base s t k) :
    -(24 * exp (-a.margin/4)) ≤ hit d (out p C v k) (ask q C f) := by
  obtain ⟨i,j,pos,le⟩ := exists_le_hit_paint hw h hp p q
    (fun i => low C (v i) k) (fun j => high C (f j))
  exact (displaced hc ha (forw i j pos) read).trans le

lemma add_reads {k : Fin a.layers} (read : a.reads base s t k) :
    dist ((L.F.left d X Y).flag (out p C v k) + (L.F.right d X Y).flag (ask q C f))
      ((L.F.left d X Y).flag (out p C v (k.val + 1))) ^ 2 ≤ 48 * exp (-a.margin/4) :=
  through_lens hw h hp p q _ _ _ (fun i j pos => station hc ha (forw i j pos) read)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil
