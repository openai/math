module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.DeskStatic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Board.Crosswind
import OAI.NumberTheory.Langlands.SplitBook.SplitBasic

/-! # Helper flags

For detecting the high side of a frame. Each helper vector is assembled
on its own batch of markers. After passing to any one path it is a
positive matrix reading, by the helper zipper. Hence the spectator
criterion, and also persistence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Crew

open EN PageMatrix Blocks

variable [Env] {p : ℕ} [Fact p.Prime] {B : Blocks p} {t : Run} {J : ℕ}
variable (C : Crew B t J)

abbrev Strip (_ : Crew B t J) := ∀ n, Zipper (B.Tape (t.s n) J)

def zF : C.Strip := fun _ => (Zipper.all _).place (B.ix J)

def zB : C.Strip := fun n => (Splicing.knots (t.xBits.le n) B.X).place (B.ix J)

def zV : C.Strip := fun n => (C.skins n).y.coil.compl.place (B.iy J)

variable {j : Fin B.r}

def zH (u : B.Y) (n : ℕ) (a : B.Helper j) : Zipper (B.Tape (t.s n) J) :=
  (a.peep (C.skins n) u).place (B.ix J)

lemma pos_F (n) :
    (C.zF n).piece.pagePoint .pos = (B.cordX (t.s n) J).pos.point := by
  rw [Zipper.pos_piece]
  congr 1
  ext w v
  rw [zF, Zipper.place_pos, Ripcord.pos, Equip.read_same]
  rfl

lemma neg_F (n) :
    (C.zF n).piece.pagePoint .neg = (B.cordX (t.s n) J).neg.negPoint := by
  rw [Zipper.neg_piece]
  congr 1
  ext w v
  rw [Zipper.neg_same, Ripcord.neg, Equip.read_same]
  change w - (C.zF n).f w = v - (C.zF n).f v ↔
    (fun a => w (.inr a)) = fun a => v (.inr a)
  have e (w : B.Tape (t.s n) J) :
      w - (C.zF n).f w = Sum.elim (fun _ => 0) (fun a => w (.inr a)) := by
    rw [zF, Zipper.place_f]
    funext k
    rcases k with x|a
    · change w (B.ix J x) - sendPort (B.ix J) _ (B.ix J x) = 0
      rw [sendPort_apply, sub_eq_zero]
      rfl
    · have hn : Sum.inr a ∉ Set.range (B.ix J) := by rintro ⟨_, h⟩; cases h
      rw [Pi.sub_apply, sendPort_miss _ _ hn, sub_zero]
      rfl
  rw [e, e]
  exact ⟨fun h => funext fun a => congrFun h (.inr a), congrArg _⟩

lemma pos_B (n) :
    (C.zB n).piece.pagePoint .pos = (B.high (t.s n) J).base.point := by
  rw [Zipper.pos_piece]
  congr 1
  ext w v
  rw [zB, Zipper.place_pos, ← Zipper.pos_same, Splicing.knots_pos]
  exact (equip_readX.read_same w v).symm

lemma pos_V (n) :
    (C.zV n).piece.pagePoint .pos =
      ((equip_suffY (s := t.s n) (C.skins n).y.pattern).read).point := by
  rw [Zipper.pos_piece]
  congr 1
  ext w v
  rw [zV, Zipper.place_pos, ← Zipper.pos_same, Fill.turn_pos, Equip.read_same]
  rfl

lemma pos_H (u n) (a : B.Helper j) :
    (C.zH u n a).piece.pagePoint .pos = (a.cord (C.skins n) u J).pos.point := by
  rw [Zipper.pos_piece]
  congr 1
  ext w v
  rw [zH, Zipper.place_pos, ← Zipper.pos_same, Helper.peep_pos, Ripcord.pos, Equip.read_same]
  rfl

namespace Station

open Langlands

variable {C} {w v : ℕ → PosReal} (S : C.Station w) [PatchTheorem]

section

variable (u : B.Y) (a : ℕ → B.Helper j)

def hat : Matrix B.X B.X S.R₀ :=
  (S.exists_print (Run.tiny_peep C.skins C.small a u)).choose

def capH : B.Sq J S.R₀ :=
  paste (B.ix J) (B.ix J) (S.hat u a)

lemma traces_H : S.Traces (fun n => C.zH u n (a n)) (S.capH u a) :=
  Traces.place (z := fun n => (a n).peep (C.skins n) u) (m := S.hat u a)
    (S.exists_print (Run.tiny_peep C.skins C.small a u)).choose_spec _

def poleH := S.book.pt .pos (S.capH u a)

end

variable {A : Batch.{0,0} t.u}
variable (P : GradeSeq.Patch C.plain A)
variable (a : ∀ n, A.shares n → B.Helper j) (u : B.Y)

def helperPath (e : A.Path) : (C.passive.win w).Flags :=
  S.poleH u (fun n => a n (e n))

def helper : (C.active.win w).Flags :=
  P.render w (S.helperPath a u)

variable [CutRepAPI]

lemma helperPath_internal : (C.passive.win w).Internal (S.helperPath a u) :=
  ⟨fun n m => (C.cab n).screen.lineFlag .pos (C.zH u n (a n m)).piece (w n),
    fun e => (S.traces_H u (fun n => a n (e n))).rep .pos⟩

lemma grades_helper (T : C.Station v) (d : WidthDiv t.u w v) (hw : P.Full w) (hv : P.Full v) :
    C.active.Grades d (S.helper P a u) (T.helper P a u) := by
  apply P.grades_render hw hv (S.helperPath_internal a u) (T.helperPath_internal a u)
  intro e
  exact (S.traces_H u (fun n => a n (e n))).grades (T.traces_H _ _) .pos d

variable [UltraResults] [SortTheorem]

lemma seal_F : S.Seal C.zF S.desk.fullX :=
  (Seal.all S).place _

lemma outside_H (a : ℕ → B.Helper j) (u) {f}
    (hf : S.desk.Exterior f) (e) :
    (f.map (S.path e)) * S.capH u a = 0 := by
  have step : S.desk.fullX.map (S.path e) * S.capH u a = S.capH u a := by
    rw [Board.fullX, map_paste, Matrix.map_one _ (map_zero _) (map_one _),
      capH, paste_mul, Matrix.one_mul]
  rw [← step, ← mul_assoc, ← Matrix.map_mul, hf.right]
  rw [Matrix.map_zero _ (map_zero _), zero_mul]

lemma spectator (l b) {f} (hf : S.desk.Exterior f) :
    0 ≤ pairing (S.helper P a u) ((S.desk.read l).pt b f) := by
  obtain ⟨e⟩ := (inferInstance : Nonempty C.batch.Path)
  rw [desk_read, S.read_plain l b (fun e' => S.path_plain_matrix hf.mem e' e),
    ← P.render_const, helper, P.pairing_render (S.helperPath_internal a u) (.const _),
    ← P.observe_const w 0]
  apply P.observe_mono w (.const _) ((S.helperPath_internal a u).pairing (.const _))
  intro e'
  let a' := fun n => a n (e' n)
  have hr := (S.traces_H u a').idem.vreg
  have hr' : VReg (f.map (S.path e)) := (hf.idem.map (S.path e).mapMatrix).vreg
  cases b
  · exact S.book.pos_pair_nonneg hr hr'
  · exact S.book.disj_pair hr hr' (S.outside_H a' u hf e)

end Station

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Crew
