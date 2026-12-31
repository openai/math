module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Desk

/-! # Graph caps of a desk

Analytic coefficient probes feed through the micro readings here. Importantly all
caps grade *before* specializing from broad to terminal width; only at terminal
width do we identify caps with probes of nearby coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open EN PageMatrix

variable {p : ℕ} [Fact p.Prime] {B : Blocks p} {t : Run} {J : ℕ}
variable {Z : Type} [Fintype Z]

namespace Blocks

variable (z : Z ↪ B.Ax J)

def cloud {S : Type} [Semiring S] (q : Matrix B.Y B.U S) (r : Matrix Z B.U S) : B.Sq J S :=
  paste (B.iu J) (B.iu J) 1 +
    paste (B.iy J) (B.iu J) q +
    paste z (B.iu J) r

lemma cloud_idem {S : Type} [Semiring S] (h : Allowed z)
    (q : Matrix B.Y B.U S) (r : Matrix Z B.U S) :
    IsIdempotentElem (cloud z q r) := by
  have ha : Apart (B.iu J) z := fun i a => Ne.symm ((h a).2 i)
  simp only [IsIdempotentElem, cloud, add_mul, mul_add, paste_mul, Matrix.mul_one,
    (B.apart_uy J).paste_mul, ha.paste_mul, add_zero]

end Blocks

namespace Crew

open Langlands

variable [Env] (C : Crew B t J)

def micCol {I K : Type} (n : ℕ) (q : Matrix I K (AinfC p)) :
    Matrix K I (C.Co n) :=
  Matrix.of fun j i => C.ink n (q i j)

section Micro

variable (z : Z ↪ B.Ax J) (n : ℕ) (q : Matrix B.U B.Y (AinfC p))
  (r : Matrix B.U Z (AinfC p))

def micCap := Blocks.cloud z (C.micCol n q) (C.micCol n r)

lemma micCap_idem (hz : Allowed z) : IsIdempotentElem (C.micCap z n q r) :=
  Blocks.cloud_idem z hz _ _

def micRay :=
  ((C.socket n).poles ((C.socket n).wireFor (B.Tape (t.s n) J))).pt .pos
    (C.mic (B.Ax J) n (C.micCap z n q r))

def micFlag (u : PosReal) : Score2 ((C.cab n).sys.win u) :=
  rayFlag 0 u (fun b => (C.cab n).screen.view (C.micRay z n q r b))

lemma micRay_isBTRay (hz : Allowed z) :
    IsBTRay 0 (fun b => (C.cab n).screen.view (C.micRay z n q r b)) := by
  have h := (C.socket n).poles_view ((C.socket n).wireFor (B.Tape (t.s n) J))
    (C.cab n).solid.to_guard
  exact h.isBTRay .pos ((C.micCap_idem z n q r hz).map (C.mic _ n)).vreg

end Micro

namespace Station

variable {C} {w v : ℕ → PosReal} (S : C.Station w)
variable [PatchTheorem] [UltraResults] [SortTheorem]
variable {I K L : Type}

/-- At one path, macro entries are lifted from the micro matrices. -/
def Fetch (e : C.batch.Path) (f : ∀ n, Matrix I K (C.Co n)) (m : Matrix I K S.R) : Prop :=
  ∀ i k, S.bay.lift S.scalar S.scalar (fun n => f n i k) = S.path e (m i k)

namespace Fetch

lemma one [DecidableEq I] (e) :
    S.Fetch (I := I) (K := I) e (fun _ => 1) 1 := by
  intro i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.one_apply_eq, map_one]
    exact S.bay.lift_aid S.scalar
  · simp only [Matrix.one_apply_ne h, map_zero]
    exact map_zero _

variable {S} {e : C.batch.Path} {f f' : ∀ n, Matrix I K (C.Co n)} {m m' : Matrix I K S.R}

lemma add (h : S.Fetch e f m) (h' : S.Fetch e f' m') : S.Fetch e (fun n => f n + f' n) (m + m') := by
  intro i k
  simp only [Matrix.add_apply, map_add]
  rw [S.bay.lift_add, h, h']

lemma sub (h : S.Fetch e f m) (h' : S.Fetch e f' m') : S.Fetch e (fun n => f n - f' n) (m - m') := by
  intro i k
  simp only [Matrix.sub_apply, map_sub]
  rw [← h, ← h', ← map_sub]
  rfl

lemma paste [DecidableEq L] [Fintype I] [Fintype K] (h : S.Fetch e f m)
    (i : I ↪ L) (j : K ↪ L) : S.Fetch e (fun n => paste i j (f n)) (paste i j m) := by
  intro l l'
  change _ = ((PageMatrix.paste i j m).map (S.path e)) l l'
  rw [map_paste]
  exact paste_entrywise i j (m.map (S.path e)) f h (map_zero _) l l'

lemma actor [Fintype I] [DecidableEq I] {f m} (h : S.Fetch (I := I) (K := I) e f m) :
    S.actor I (m.map (S.path e)) = S.bay.lift (S.grid I) (S.grid I) (fun n => C.mic I n (f n)) :=
  S.actor_lift I f h

end Fetch

variable [CutRepAPI]

lemma fetch_col (q : C.reel.Series (Matrix I K (AinfC p))) (e) :
    S.Fetch e (fun n => C.micCol n (q n (e n))) (S.desk.col q) :=
  fun k i => (S.path_paint e (fun n m => q n m i k)).symm

section Cap

variable (z : Z ↪ B.Ax J) (Q : C.reel.Series (Matrix B.U B.Y (AinfC p)))
  (R : C.reel.Series (Matrix B.U Z (AinfC p)))

def capOp : B.Sq J S.R :=
  Blocks.cloud z (S.desk.col Q) (S.desk.col R)

lemma capOp_idem (hz : Allowed z) : IsIdempotentElem (S.capOp z Q R) :=
  Blocks.cloud_idem z hz _ _

def capPath (e : C.batch.Path) :=
  S.book.pt .pos ((S.capOp z Q R).map (S.path e))

lemma capPath_internal (hz : Allowed z) : (C.passive.win w).Internal (S.capPath z Q R) :=
  S.internal .pos (S.capOp_idem z Q R hz).vreg

lemma desk_cap (l) :
    S.desk.cap l z Q R = (S.patch l).render w (S.capPath z Q R) := by
  rw [Board.cap, Board.pad_paste, block_eq, block_eq, desk_read]
  exact S.read_pt l .pos (S.capOp z Q R)

lemma fetch_cap (e) :
    S.Fetch e (fun n => C.micCap z n (Q n (e n)) (R n (e n))) (S.capOp z Q R) :=
  (((Fetch.one S e).paste (B.iu J) (B.iu J)).add
    ((S.fetch_col Q e).paste (B.iy J) (B.iu J))).add ((S.fetch_col R e).paste z (B.iu J))

lemma capPath_rep (hz : Allowed z) (e) :
    (C.passive.win w).Rep
      (fun n => C.micFlag z n (Q n (e n)) (R n (e n)) (w n))
      (S.capPath z Q R e) := by
  rw [capPath, book_pt]
  refine S.head.rep .one .pos ?_ (fun n => C.micRay z n (Q n (e n)) (R n (e n)))
    (.of_forall fun n => C.micRay_isBTRay z n _ _ hz) ?_
  · exact (((S.capOp_idem z Q R hz).map (S.path e).mapMatrix).map (S.actor _)).vreg
  · intro b _
    rw [(S.fetch_cap z Q R e).actor]
    exact S.bay.rep_poles S.page (fun n => C.mic (B.Ax J) n
      (C.micCap z n (Q n (e n)) (R n (e n)))) .pos b

lemma grades_cap (hz : Allowed z) (T : C.Station v) (d : WidthDiv t.u w v) (l)
    (hw : (S.patch l).Full w) (hv : (T.patch l).Full v) (h : S.patch l = T.patch l) :
    C.active.Grades d (S.desk.cap l z Q R) (T.desk.cap l z Q R) := by
  rw [desk_cap, desk_cap, h]
  rw [h] at hw
  apply GradeSeq.Patch.grades_render _ hw hv (S.capPath_internal z Q R hz)
    (T.capPath_internal z Q R hz)
  intro e
  exact BTProb.grades_rayFlag S.head.sm d
    (.of_forall fun n => C.micRay_isBTRay z n (Q n (e n)) (R n (e n)) hz)
    (S.capPath_rep z Q R hz e) (T.capPath_rep z Q R hz e)

end Cap

end Station

end Crew

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
