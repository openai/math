module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Pool
import OAI.Analysis.Langlands.Growth.Tropical
import OAI.NumberTheory.Langlands.GaloisReciprocity.PaneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.LeftMarginal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelCrop

/-!
# Resolving pooled lenses at pixel pairs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


namespace Pool

variable (p : Pool F C f s b)

/-- Pane pair. -/
abbrev Pane (_p : Pool F C f s b) := f.Pane s b × (f.headPix s).pane
abbrev Edge := (↥p.P) × p.Pane
abbrev xPix (_p : Pool F C f s b) := f.pix s b
abbrev yPix (_p : Pool F C f s b) := f.headPix s
abbrev U (j : p.Pane) := p.xPix.shape j.1
abbrev V (j : p.Pane) := p.yPix.shape j.2
abbrev small (e : p.Edge) := F.lens (p.d e.1) (p.U e.2) (p.V e.2)
abbrev stage (e : p.Edge) := (p.small e).screen

def edgeArea (e : p.Edge) := (p.d e.1).area (p.U e.2) (p.V e.2)
def ratio (e : p.Edge) := p.edgeArea e / p.area e.1
def edgeWt (e : p.Edge) := p.edgeArea e / p.den
def avg (g : p.Edge → ℝ) : ℝ := ∑ e, p.edgeWt e * g e

lemma panes (i : p.P) : (p.d i).Panes p.X p.Y p.U p.V :=
  (p.d i).panes_prod p.xPix.partition p.yPix.partition

lemma edge_on (e : p.Edge) : (p.d e.1).On (p.U e.2) (p.V e.2) :=
  (p.panes e.1).onPane (p.star.on e.1) _

include p

lemma focusLaw : F.FocusLaw := p.h.ready.sound.toFocusLaw


def focus (e : p.Edge) : Beam (p.screen e.1) (p.stage e) :=
  p.focusLaw.focus (p.star.on e.1) ((p.panes e.1).left e.2) ((p.panes e.1).right e.2)

lemma split (i : p.P) :
    Split (p.screen i) (fun j => p.stage (i,j)) (fun j => p.focus (i,j))
      (fun j => p.ratio (i,j)) :=
  p.focusLaw.focus_split (p.star.on i) (p.panes i)

lemma focus_exact (e : p.Edge) : (p.focus e).Exact :=
  (p.split e.1).exact e.2

lemma edge_nn (e : p.Edge) : 0 ≤ p.edgeWt e :=
  div_nonneg ((p.d _).area_nonneg _ _) p.den_pos.le

lemma w_ratio (i : p.P) (j : p.Pane) : p.w i * p.ratio (i,j) = p.edgeWt (i,j) := by
  rw [w, div_mul_eq_mul_div]
  exact congrArg (· / p.den) ((p.panes i).area_mul_ratio j)

lemma avg_eq (g) :
    p.avg g = ∑ i, p.w i * (∑ j, p.ratio (i,j) * g (i,j)) := by
  simp only [avg, Fintype.sum_prod_type, Finset.mul_sum, ← mul_assoc, w_ratio]

lemma edge_total : ∑ e, p.edgeWt e ≤ 2 := by
  apply le_trans _ p.total
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  rw [w]
  simp only [edgeWt, ← Finset.sum_div]
  exact le_of_eq (congrArg (· / p.den) (p.panes i).sum.symm)

lemma avg_add (g h) : p.avg (fun e ↦ g e + h e) = p.avg g + p.avg h := by
  simp [avg, mul_add, Finset.sum_add_distrib]

lemma avg_const {a : ℝ} (ha : 0 ≤ a) : p.avg (fun _ ↦ a) ≤ 2*a := by
  unfold avg
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right p.edge_total ha

lemma avg_mono {g h} (hle : ∀ e, 0 < p.edgeWt e → g e ≤ h e) :
    p.avg g ≤ p.avg h := by
  apply Finset.sum_le_sum
  intro e _
  rcases (p.edge_nn e).eq_or_lt with hz | hp
  · simp [← hz]
  exact mul_le_mul_of_nonneg_left (hle e hp) hp.le

lemma witness {e : p.Edge} (he : 0 < p.edgeWt e) :
    ∃ x y, (p.U e.2).thick x ≠ 0 ∧ (p.V e.2).thick y ≠ 0 ∧ Joins K (p.d e.1) x y := by
  have h : p.edgeArea e ≠ 0 := ((div_pos_iff_of_pos_right p.den_pos).mp he).ne'
  obtain ⟨z,k,hz,hk⟩ := LeftMarginal.witness (p.d e.1) _ _ h
  refine ⟨_, _, hz, hk, ?_⟩
  unfold Joins Shot.jump
  cases (p.d e.1).start
  · exact ⟨k, rfl⟩
  · exact ⟨k, inv_mul_cancel_right _ _⟩

def blaze (e : p.Edge) := (p.focus e).comp (p.left e.1)
def glint (e : p.Edge) := (p.focus e).comp (p.right e.1)

lemma blaze_eq (e : p.Edge) :
    p.blaze e = (p.small e).left.comp (p.xPix.proj F e.2.1) := by
  exact (p.focusLaw.toHasFocus.isFocus _ _ _).left

lemma glint_eq (e : p.Edge) :
    p.glint e = (p.small e).right.comp (p.yPix.proj F e.2.2) :=
  (p.focusLaw.toHasFocus.isFocus _ _ _).right

/-- Flags on fine lens screens. -/
abbrev Scene (A : Alphabet) := ∀ e : p.Edge, (p.stage e).Flag A

variable {A : Alphabet}

def gap (x y : p.Scene A) : ℝ := p.avg fun e ↦ mist (x e) (y e)

def seeL (x : (F.slot p.X).Flag A) : p.Scene A := fun e => (p.blaze e).flag x
def seeR (x : (F.slot p.Y).Flag A) : p.Scene A := fun e => (p.glint e).flag x

lemma gap_nonneg (x y : p.Scene A) : 0 ≤ p.gap x y :=
  Finset.sum_nonneg fun e _ => mul_nonneg (p.edge_nn e) (mist_nonneg ..)

lemma gap_comm (x y : p.Scene A) : p.gap x y = p.gap y x :=
  congrArg p.avg (funext fun _ => mist_comm _ _)

@[simp] lemma gap_self (x : p.Scene A) : p.gap x x = 0 := by simp [gap, avg]

lemma gap_triangle (x y z : p.Scene A) : p.gap x z ≤ p.gap x y + p.gap y z := by
  unfold gap
  rw [← avg_add]
  exact p.avg_mono fun _ _ => mist_triangle ..

lemma gap_triangle4 (x y z w : p.Scene A) :
    p.gap x w ≤ p.gap x y + p.gap y z + p.gap z w :=
  (p.gap_triangle x z w).trans (add_le_add_left (p.gap_triangle x y z) _)

lemma gap_add (x y z w : p.Scene A) :
    p.gap (x+y) (z+w) ≤ p.gap x z + p.gap y w := by
  unfold gap
  rw [← avg_add]
  exact p.avg_mono fun _ _ => mist_add ..

lemma gap_rename (g : p.Edge → Equiv.Perm A) (x y : p.Scene A) :
    p.gap (fun e => rename (g e) (x e)) (fun e => rename (g e) (y e)) = p.gap x y := by
  simp [gap]

lemma gap_focus (x y : ∀ i, (p.screen i).Flag A) :
    p.gap (fun e => (p.focus e).flag (x e.1)) (fun e => (p.focus e).flag (y e.1)) =
      ∑ i, p.w i * mist (x i) (y i) := by
  rw [gap, avg_eq]
  exact Finset.sum_congr rfl fun i _ => congrArg (p.w i * ·) ((p.split i).d1_eq (x i) (y i)).symm

lemma gap_seeL (x y : (F.slot p.X).Flag A) :
    p.gap (p.seeL x) (p.seeL y) =
      ∑ i, p.w i * mist ((p.left i).flag x) ((p.left i).flag y) := by
  unfold seeL
  simp only [blaze, Beam.flag_comp]
  exact p.gap_focus (fun i => (p.left i).flag x) (fun i => (p.left i).flag y)

lemma seeL_le (x y : (F.slot p.X).Flag A) :
    p.gap (p.seeL x) (p.seeL y) ≤ 2 * mist x y :=
  (p.gap_seeL x y).trans_le ((p.left_bal.toThin.mono p.slope_le).d1_le x y)

lemma seeR_le (x y : (F.slot p.Y).Flag A) :
    p.gap (p.seeR x) (p.seeR y) ≤ 2 * mist x y := by
  unfold seeR
  simp only [glint, Beam.flag_comp]
  exact (p.gap_focus (fun i => (p.right i).flag x) (fun i => (p.right i).flag y)).trans_le
    (p.right_thin.d1_le x y)

lemma seeL_rotate (g : _ → Equiv.Perm A) (x) :
    p.seeL (p.xPix.rotate g x) = fun e => rename (g e.2.1) (p.seeL x e) := by
  funext e
  simp [seeL, blaze_eq, p.xPix.proj_rotate p.h.slot, rename]

lemma seeR_rotate (g : _ → Equiv.Perm A) (x) :
    p.seeR (p.yPix.rotate g x) = fun e => rename (g e.2.2) (p.seeR x e) := by
  funext e
  simp [seeR, glint_eq, p.yPix.proj_rotate p.h.slot, rename]

lemma gap_defect {x y : (F.slot p.X).Flag A} {a r : ℝ}
    (hx : x.InRange (-a) a) (hy : y.InRange (-r) r)
    (tx : (F.fee _).toll a x ≤ ↑(c.z 1000000))
    (ty : (F.fee _).toll r y ≤ ↑(c.z 1000000)) :
    p.gap (p.seeL (x+y)) (p.seeL x + p.seeL y) ≤ c.z (-1000000) := by
  have he := p.gap_focus (fun i => (p.left i).flag (x+y))
    (fun i => (p.left i).flag x + (p.left i).flag y)
  simp only [(p.focus_exact _).flag_add] at he
  unfold seeL
  simp only [blaze, Beam.flag_comp]
  exact he.trans_le (p.defect hx hy tx ty)

def west (a : F.board.Flag A) := p.seeL ((F.reduce _).flag a)
def east (a : F.board.Flag A) := p.seeR ((F.reduce _).flag a)

lemma west_le (x y : F.board.Flag A) : p.gap (p.west x) (p.west y) ≤ 2 * mist x y :=
  (p.seeL_le _ _).trans (mul_le_mul_of_nonneg_left ((p.h.slot.reduction _).d1_le x y) zero_le_two)

lemma east_le (x y : F.board.Flag A) : p.gap (p.east x) (p.east y) ≤ 2 * mist x y :=
  (p.seeR_le _ _).trans (mul_le_mul_of_nonneg_left ((p.h.slot.reduction _).d1_le x y) zero_le_two)

lemma flare_transfer (hb : FitsBand c.T b) (x : f.Fire s S A) :
    p.gap (p.west (p.h.flare x)) (p.east (p.h.flare x)) ≤ c.z (-1000000) := by
  let l (i : p.P) := (lookL F (p.d i) p.X p.Y).flag (p.h.flare x)
  let r (i : p.P) := (lookR F (p.d i) p.X p.Y).flag (p.h.flare x)
  have hm : ∑ i, p.area i * mist (l i) (r i) ≤ c.z 20000 :=
    (p.h.venue hb).match_tower x p.d p.star
  have he := p.gap_focus l r
  rw [p.rescale] at he
  apply le_trans _ ((div_le_div_of_nonneg_right hm p.den_pos.le).trans
    (by tropical unfold [Tempo.z] [p.den_floor, p.h.big.stock]))
  rw [← he]
  unfold west east seeL seeR
  simp only [l, r, lookL, lookR, blaze, glint, Beam.flag_comp]
  exact le_refl _

end Pool
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
