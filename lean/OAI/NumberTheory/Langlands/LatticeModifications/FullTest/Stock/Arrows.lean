module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestSyntax
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Postage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire

/-!
# Matrix criterion for the full tester arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Filter

variable {I : Type} {M : Machine I} {S : Stock M}

section
variable {p q r : Batch M.N} {f g : MX M p q}

open Shuttle

private theorem null_iff :
    S.Null f ↔ ∀ᶠ i in S.U.f, ∀ j, Spectres.shadeMat (S.v.lamp i).eye (f.val i j) = 0 := by
  unfold Null
  apply eventually_congr
  refine .of_forall fun i => forall_congr' fun j => ⟨fun h => ?_, fun h k l => ?_⟩
  · exact funext fun k => funext fun l => h k l
  · exact congrFun (congrFun h k) l

theorem Null.same (h : f.Same S.U 0) : S.Null f := by
  rw [null_iff]
  filter_upwards [h] with i t j
  rw [t,MX.zero_val,map_zero]

theorem Null.add (h : S.Null f) (k : S.Null g) : S.Null (f+g) := by
  rw [null_iff] at *
  filter_upwards [h,k] with i a b j
  rw [MX.add_val,map_add,a,b,add_zero]

theorem Null.smul (h : S.Null f) (c : ℚ) : S.Null (c • f) := by
  rw [null_iff] at *
  filter_upwards [h] with i a j
  rw [MX.smul_val,map_rat_smul,a,smul_zero]

theorem Null.seq (h : S.Null f) (k : MX M q r) : S.Null (f.seq k) := by
  rw [null_iff] at *
  filter_upwards [h] with i a j
  rw [MX.seq_val,Spectres.seq,a,Mat.zero_seq]

theorem Null.pre (h : S.Null f) (k : MX M r p) : S.Null (k.seq f) := by
  rw [null_iff] at *
  filter_upwards [h] with i a j
  rw [MX.seq_val,Spectres.seq,a,Mat.seq_zero]

theorem Null.wl (h : S.Null f) (r) : S.Null (f.wl r) := by
  rw [null_iff] at *
  filter_upwards [h] with i a j
  rw [MX.wl_val,Spectres.wl,a]
  apply add_left_cancel (a := (0 : Mat (M.R i) (S.v.lamp i).eye.active (p i) (q i)).wl (r i))
  rw [←Mat.wl_add,add_zero,add_zero]

theorem Null.wr (h : S.Null f) (r) : S.Null (f.wr r) := by
  rw [null_iff] at *
  filter_upwards [h] with i a j
  rw [MX.wr_val,Spectres.wr,a]
  apply add_left_cancel (a := (0 : Mat (M.R i) (S.v.lamp i).eye.active (p i) (q i)).wr (r i))
  rw [←Mat.wr_add,add_zero,add_zero]

end

section
variable {b : Bool} {p q : Sheet M.N Idle} {f : MX M p.box q.box}

theorem go_iff :
    S.book.Go b p q f ↔
    f.Uses S.U S.w.region ∧
    (b = true → S.Null f) ∧
    (¬ p.tag.width ≤ q.tag.width → f.Same S.U 0) := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | invited h => exact ⟨h.2.1,h.2.2,fun n => (n h.1).elim⟩
    | soft _ i => exact ⟨i.1,by simp,i.2.2⟩
    | id _ => exact ⟨MX.uses_id,by simp,by simp⟩
    | zero h => exact ⟨MX.uses_zero.congr h.symm,fun _ => .same h,fun _ => h⟩
    | add _ _ i j =>
      exact ⟨i.1.add j.1,fun h => (i.2.1 h).add (j.2.1 h),
        fun n => by simpa using (i.2.2 n).add (j.2.2 n)⟩
    | smul _ _ i =>
      refine ⟨i.1.smul _,fun h => (i.2.1 h).smul _,fun n => ?_⟩
      filter_upwards [i.2.2 n] with _ a j
      rw [MX.smul_val,a,MX.zero_val,smul_zero]
    | @seq _ _ p q _ f g _ _ _ i j =>
      refine ⟨i.1.seq j.1,fun h => ?_,fun n => ?_⟩
      · rcases Bool.or_eq_true_iff.mp h with h|h
        · exact (i.2.1 h).seq _
        · exact (j.2.1 h).pre _
      · by_cases e : p.tag.width ≤ q.tag.width
        · simpa using (MX.Same.refl f).seq (j.2.2 (fun h => n (e.trans h)))
        · simpa using (i.2.2 e).seq (.refl g)
    | @wl _ _ _ _ r _ _ _ _ i =>
      refine ⟨i.1.wl _,fun h => (i.2.1 h).wl _,fun n => ?_⟩
      have h := i.2.2 (fun h => n (add_le_add (le_refl r.tag.width) h))
      simpa using h.wl r.box
  · rintro ⟨u,v,w⟩
    by_cases e : p.tag.width ≤ q.tag.width
    · exact .invited ⟨e,u,v⟩
    · exact .zero (w e)

theorem uses (h : S.book.Go b p q f) : f.Uses S.U S.w.region :=
  (go_iff.mp h).1

theorem go (w : p.tag.width ≤ q.tag.width) (m : f.Uses S.U S.w.region) :
    S.book.Go false p q f := .invited ⟨w,m,by simp⟩

theorem go_wr (h : S.book.Go b p q f) (r : Sheet M.N Idle) :
    S.book.Go b (p*r) (q*r) (f.wr r.box) := by
  rw [go_iff] at *
  refine ⟨h.1.wr _,fun e => (h.2.1 e).wr _,fun n => ?_⟩
  have d := h.2.2 fun e => n (add_le_add e (le_refl r.tag.width))
  simpa using d.wr r.box

theorem go_wl (h : S.book.Go b p q f) (r : Sheet M.N Idle) :
    S.book.Go b (r*p) (r*q) (f.wl r.box) := by
  rw [go_iff] at *
  refine ⟨h.1.wl _,fun e => (h.2.1 e).wl _,fun n => ?_⟩
  have d := h.2.2 fun e => n (add_le_add (le_refl r.tag.width) e)
  simpa using d.wl r.box

end

open _root_.CategoryTheory

section
variable {p q : S.Packet} {x y : MX M p.val.box q.val.box}

theorem arrow_zero (hx : S.book.Go false p.val q.val x) :
    S.book.arrow p q x = 0 ↔ S.Null x := by
  rw [S.book.arrow_zero_iff hx]
  rw [go_iff] at *
  exact ⟨fun h => h.2.1 rfl, fun h => ⟨hx.1,fun _ => h,hx.2.2⟩⟩

theorem arrow_eq
    (hx : S.book.Go false p.val q.val x) (hy : S.book.Go false p.val q.val y) :
    S.book.arrow p q x = S.book.arrow p q y ↔ S.Null (x-y) := by
  rw [←sub_eq_zero, ←map_sub, arrow_zero (hx.sub hy)]

/-- All and only germ-equality of authorized matrices. -/
theorem arrow_germ
    (hx : S.book.Go false p.val q.val x) (hy : S.book.Go false p.val q.val y) :
    S.book.arrow p q x = S.book.arrow p q y ↔
      ∀ᶠ i in S.U.f, ∀ j k l,
        (S.v.lamp i).eye.map ((x.val i j).at k l).arr =
        (S.v.lamp i).eye.map ((y.val i j).at k l).arr := by
  rw [arrow_eq hx hy,Null]
  apply eventually_congr
  refine .of_forall fun i => forall_congr' fun j => forall_congr' fun k => forall_congr' fun l => ?_
  conv_rhs => rw [←sub_eq_zero,← Bench.Eye.map_sub]
  rfl

theorem hom_zero (h : ¬ p.val.tag.width ≤ q.val.tag.width) (f : p ⟶ q) : f = 0 := by
  let g := S.book.rep f
  have i : S.book.Go false p.val q.val g := S.book.go_rep f
  rw [← S.book.arrow_rep f,arrow_zero i]
  exact Null.same ((go_iff.mp i).2.2 h)

end

theorem Null.map {p q} {f : MX M p q} (h : S.Null f) :
    ∀ᶠ i in S.U.f, S.v.map f i = 0 := by
  filter_upwards [null_iff.mp h] with i a
  rw [← Viewer.map_zero (p := p) (q := q)]
  apply Shuttle.flood_map
  rw [Shuttle.flood_zero]
  exact a _

private theorem see {B : Bench} {H : Heart} (e : B.Eye H)
    {R : Graded B.N Grade} {X Y : B.N} {g k}
    (f : Car R B.A g X Y) (d : 0 + g = k)
    (h : e.map (f.act d) = 0) : e.map f.arr = 0 := by
  have : k = g := d.symm.trans (zero_add g)
  subst_vars
  rw [← f.eta_act, e.map_seq,h,Mor.seq_zero]

theorem null_shot {q} (mask : ∀ i, Subsingleton (M.Mask i))
    (f : Shot M q) (h : ∀ᶠ i in S.U.f, S.v.map f i = 0) : S.Null f := by
  filter_upwards [h] with i a j k l
  have := mask i
  obtain rfl : j = S.v.mask i := Subsingleton.elim ..
  have d : 0 + (((q i).term l).g - 0) = ((q i).term l).g := by rw [sub_zero,zero_add]
  apply see (d := d)
  change (S.v.lamp i).eye.map (Ent.eval ((f.val i (S.v.mask i)).at k l)) = 0
  rw [←Machine.fire_cell, Bench.Eye.map_seq, Bench.Eye.map_seq]
  change (S.v.lamp i).eye.map (M.fire i _) = 0 at a
  rw [a,Mor.zero_seq,Mor.seq_zero]

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
