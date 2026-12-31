module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Desk

/-! # Static readings on desk

A few important horizontal readings are *static*: represented by common
pages at every path and every station, hence grade. This covers also the
combined suffix + padding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open EN PageMatrix

namespace Zipper

variable {A : Type} [AddCommGroup A] {K I J : Type}
variable {i : I ↪ K} {j : J ↪ K}

lemma fetch_placed (z : Zipper (I → A)) (x : K → A) :
    fetchPort i ((z.place i).f x) = z.f (fetchPort i x) :=
  fetch_send ..

lemma fetch_apart (h : Apart i j) (u : Zipper (J → A)) (x : K → A) :
    fetchPort i ((u.place j).f x) = 0 := by
  funext a
  exact sendPort_miss j _ (by rintro ⟨b, hb⟩; exact h a b hb.symm)

def twin (h : Apart i j) (z : Zipper (I → A)) (u : Zipper (J → A)) : Zipper (K → A) where
  f x := (z.place i).f x + (u.place j).f x
  zero := by rw [zero, zero, add_zero]
  splice x y := by
    congr 1
    · rw [place_f, map_add, map_add, map_sub, map_add, fetch_placed, fetch_placed,
          fetch_apart h, fetch_apart h, add_zero, add_zero, splice, place_f]
    · rw [place_f, map_add, map_add, map_sub, map_add, fetch_placed, fetch_placed,
          fetch_apart h.symm, fetch_apart h.symm, zero_add, zero_add, splice, place_f]

end Zipper

namespace Crew.Station

variable [Env] [SortTheorem] [UltraResults] [PatchTheorem]
variable {p : ℕ} [Fact p.Prime] {B : Blocks p} {t : Run} {J : ℕ}
variable {C : Crew B t J} {w v : ℕ → PosReal} (S : C.Station w)
variable {I K L : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L]

def Seal (z : ∀ n, Zipper (t.Grid p I n)) (m : Matrix I I S.R) : Prop :=
  ∀ e, S.Traces z (m.map (S.path e))

namespace Seal

lemma all : S.Seal (I := I) (fun _ => .all _) 1 := by
  intro e
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  exact Traces.all S

variable {S} {z : ∀ n, Zipper (t.Grid p I n)} {m : Matrix I I S.R} (h : S.Seal z m)

include h

lemma compl : S.Seal (fun n => (z n).compl) (1 - m) := by
  intro e
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
  exact (h e).compl

lemma place (i : I ↪ K) : S.Seal (fun n => (z n).place i) (paste i i m) := by
  intro e
  rw [map_paste]
  exact (h e).place i

lemma twin {i : I ↪ K} {j : L ↪ K} {u g} (h' : S.Seal (I := L) u g) (ha : Apart i j) :
    S.Seal (fun n => .twin ha (z n) (u n)) (paste i i m + paste j j g) := by
  intro e
  rw [Matrix.map_add _ (map_add _)]
  exact (h.place i e).print.add (h'.place j e).print

lemma path (e e') : m.map (S.path e) = m.map (S.path e') :=
  (h e).print.eq (h e').print fun _ _ => rfl

end Seal

variable [CutRepAPI]

namespace Seal

variable {S} {T : C.Station v} {z : ∀ n, Zipper (B.Tape (t.s n) J)}
  {m : B.Sq J S.R} (h : S.Seal z m)

include h

lemma point (l a e) :
    (S.desk.read l).pt a m = C.plain.copyFlag w (S.book.pt a (m.map (S.path e))) := by
  rw [desk_read]
  exact S.read_plain l a (fun e' => h.path e' e)

lemma grades {m'} (h' : T.Seal z m') (l l' a) (d : WidthDiv t.u w v) :
    C.active.Grades d ((S.desk.read l).pt a m) ((T.desk.read l').pt a m') := by
  obtain ⟨e⟩ := (inferInstance : Nonempty C.batch.Path)
  rw [h.point l a e, h'.point l' a e]
  exact ((h e).grades (h' e) a d).copy _

end Seal

lemma seal_pref (d : t.Bits) :
    S.Seal (fun n => Splicing.knots (d.le n) I) (diagConst (S.desk.pref d)) := by
  intro e
  rw [map_diagConst, desk_pref, path_embed]
  exact S.traces_pref I d

lemma seal_back (d : t.Bits) :
    S.Seal (I := I) (fun n => .array (fun _ => d.rear p n)) (diagConst (S.desk.back d)) := by
  intro e
  rw [map_diagConst, desk_back, path_embed]
  exact S.traces_back I d

lemma seal_y : S.Seal (fun n => (C.skins n).y.coil) S.desk.yPref := by
  intro e
  rw [desk_yPref]
  convert S.traces_coil using 1
  ext i j
  exact S.path_embed e (S.coil i j)

lemma seal_xTail :
    S.Seal (fun n => ((Splicing.knots (t.xBits.le n) B.X).compl.place (B.ix J))) S.desk.xTail := by
  rw [Board.xTail, diag_one_sub]
  exact (S.seal_pref _).compl.place _

lemma seal_yTail :
    S.Seal (fun n => (C.skins n).y.coil.compl.place (B.iy J)) S.desk.yTail :=
  S.seal_y.compl.place _

lemma seal_pad :
    S.Seal (fun _ => (Zipper.all _).place (B.iu J)) S.desk.pad := by
  rw [Board.pad_paste]
  exact (Seal.all S).place _

lemma seal_lift (d : t.Bits) :
    S.Seal (fun n => .twin B.apart_sn (.array (fun _ => t.yBits.rear p n))
      (.array (fun _ => d.rear p n))) (S.desk.liftU d) := by
  rw [Board.liftU_eq]
  exact (S.seal_back _).twin (S.seal_back _) _

lemma grades_static (T : C.Station v) (d : WidthDiv t.u w v) (l a) :
    C.active.Grades d (S.desk.staticRay l a) (T.desk.staticRay l a) := by
  cases a with
  | suffix =>
    simp only [Board.staticRay, Board.pad_paste, block_eq]
    exact ((Seal.all S).twin S.seal_y.compl (B.apart_uy J)).grades
      ((Seal.all T).twin T.seal_y.compl _) l l .pos d
  | negPad =>
    exact S.seal_pad.grades T.seal_pad l l .neg d
  | negY =>
    simp only [Board.staticRay, block_eq]
    exact (S.seal_y.place (B.iy J)).grades (T.seal_y.place _) l l .neg d
  | lift u =>
    simp only [Board.staticRay, block_eq]
    exact ((S.seal_lift u).place (B.iu J)).grades ((T.seal_lift u).place _) l l .pos d

end Crew.Station

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
