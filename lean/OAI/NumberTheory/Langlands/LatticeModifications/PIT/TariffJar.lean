module
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tariff.LeakCell
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Stitch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spat
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-!
# Annual tariff

Aggregate an entry pricing over a whole shot after prefixing by
one text. Each blend is charged at an ordinary mark. Leakage separate.
A fresh receipt lets the signed source through the payloads.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

namespace Lamp

variable {B : Bench} (p : Lamp B)

theorem gap_head_tail {X Y x : p.C} {J : Type} [Fintype J] {y : J → p.C}
    (a : Cable (fun _ : Unit => x) X) (b : Cable y Y)
    (U : Sb x) (V : ∀ j, Sb (y j)) (f : Mor X Y) :
    p.gap (f.push (a.cut fun _ => U)) (b.cut V) ≤
      ∑ j, p.gap ((a.incl () ≫ₐ f ≫ₐ b.proj j).push U) (V j) := by
  have h : a.cut (fun _ => U) ≤ (a.incl ()).push U :=
    a.cut_le.mpr fun | () => le_rfl
  refine (p.gap_mono (f.push_mono h) _).trans ?_
  let W j := (b.proj j).pull (V j)
  have w : Finset.univ.inf W ≤ b.cut V :=
    b.le_cut.mpr fun j => Mor.push_le_iff.mpr (Finset.inf_le (Finset.mem_univ j))
  refine (p.gap_anti _ w).trans ((p.gap_inf_sum ..).trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Mor.seq_push,Mor.seq_push,p.gap_gc (b.proj j)]

theorem Good.tariff {p : Lamp B} {X : B.N} (h : p.Good) (U V : p.Cut X) (E : B.N) :
    p.gap (p.wr U E) (p.wr V E) = p.gap U V * B.rank E := h.ν_defect_wr ..

end Lamp

variable {I : Type} {M : Machine I} {i : I} {p : Lamps M}

namespace Tariff

def cellDebt (P Q S : Plate p) (A B : Tokens) (e t z : Slip M i) :=
  (p i).gap
    ((kick (p i) (e.root ∪ B) (A ∪ B) e.fee).push
      ((kick (p i) (e.root ∪ t.root) (e.root ∪ B) t.fee).push
        (P.product Q i e.root t.root (e.root ∪ t.root))))
    (S.signed i (A ∪ B) z)

variable {q : Pkt (M.N i) Grade}

abbrev bake (A) (q : Pkt (M.N i) Grade) := (M.perch i A).mul q

abbrev dough (A) := bake A (box M i)

def silver (p : Lamps M) (A) (f : ShotHere q) :=
  (p i).eye.map (M.fire i (f.wl (M.perch i A)))

def doughDial (M : Machine I) (i : I) (A) :
    Dial M i (bake A (box M i)) (fun _ : Unit => A) (fun _ => tUnit _) where
  idx := (Equiv.punitProd _).symm
  pos _ := (penny.pos ()).baste (by rw [deg_empty, add_zero])

variable {A : Tokens} (d : Good q) (u : ∀ j, Disjoint A (L q j))

def bakeDial : Dial M i (bake A q) (fun j => A ∪ L q j) (W q) where
  idx := (Equiv.punitProd _).symm
  pos j := ((Dial.basic d).pos j).baste (deg_union (u j)).symm

variable {d}

variable {f g : ShotHere q}

theorem bake_silver {j x} (a : Entry d f j x) :
    ((doughDial M i A).cord (p i)).incl () ≫ₐ silver p A f ≫ₐ
      ((bakeDial d u).cord (p i)).proj j =
        act A (A ∪ L q j) ((p i).eye.map x) := by
  unfold silver
  rw [Dial.cord_cell,act_map]
  unfold Entry at a
  have w := a.baste (show deg A + deg ∅ = deg A by rw [deg_empty, add_zero])
    (deg_union (u j)).symm
  rw [M.mul_grade i (deg_union (u j)).symm]
  unfold Dial.entry
  erw [Mat.wl_same f (M.perch i A) () () j]
  exact congrArg (p i).eye.map w.read

variable {t : Scalar (p i).C}

def copper (p : Lamps M) (A) (t : Scalar (p i).C) (f g : ShotHere q) :=
  silver p A f - silver p A g ≫ₐ t.app _

theorem bake_copper (c : (p i).Compatible t)
    {j x y} (a : Entry d f j x) (b : Entry d g j y) :
    ((doughDial M i A).cord (p i)).incl () ≫ₐ copper p A t f g ≫ₐ
      ((bakeDial d u).cord (p i)).proj j =
        act A (A ∪ L q j) ((p i).eye.map x - (p i).eye.map y ≫ₐ t.app _) := by
  unfold copper
  erw [act_leak c,← bake_silver u a,← bake_silver u b,Mor.sub_seq,Mor.seq_sub]
  simp only [Mor.seq_assoc]
  erw [← scalar_nat]; rfl

theorem slip_apart {J : Type} [Fintype J] (l : Lamp (M.bench i))
    {X Y : J → M.N i} (x : ∀ j, Mor (l.eval (X j)) (l.eval (Y j)))
    (w : Wealth M) (a : 0 ≤ A.width) :
    ∃ e : Slip M i, e.Valid A ∧ ∀ j, l.eye.active.Commute (l.eye.map e.fee) (x j) := by
  classical
  let s := (M.bench i).S
  have aux (t : Finset J) :
      ∃ r, s.Tiny r ∧ ∀ j ∈ t, l.eye.store.Supports r (x j) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨⊥,s.tiny_bot, by simp⟩
    | @insert j t _ ih =>
      obtain ⟨r,h,v⟩ := ih
      obtain ⟨r',h',v'⟩ := l.eye.store.exists_tiny (x j)
      refine ⟨_,h.sup h',fun k m => ?_⟩
      rcases Finset.mem_insert.mp m with rfl|m
      · exact v'.mono le_sup_right
      · exact (v k m).mono le_sup_left
  obtain ⟨r,h,v⟩ := aux Finset.univ
  obtain ⟨e,k,q⟩ := slip_bank (w i) (s.bank_top.sdiff h) a
  exact ⟨e,k,fun j => (l.eye.supports_map q).commute (v j (Finset.mem_univ j))
    disjoint_sdiff_self_left⟩

theorem cat {e : Slip M i} (h : e.Valid A) : CatWords e.root e.rest A := by
  rw [h.rest]
  exact ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h.principal.subset⟩

theorem cat_left {e : Slip M i} (h : e.Valid A) {B} (b : Disjoint B A) :
    CatWords (B ∪ e.root) e.rest (B ∪ A) :=
  ⟨Finset.disjoint_union_left.mpr
      ⟨b.mono_right (by rw [h.rest]; exact Finset.sdiff_subset), (cat h).disj⟩,
    by rw [Finset.union_assoc,(cat h).eq]⟩

theorem cat_right {e : Slip M i} (h : e.Valid A) {B} (b : Disjoint A B) :
    CatWords (e.root ∪ B) e.rest (A ∪ B) := by
  rw [Finset.union_comm e.root,Finset.union_comm A]
  exact cat_left h b.symm

variable {Q : Plate p} {r : q.idx → Slip M i}

include u in
theorem jar (c : (p i).Compatible t) (m : (p i).Full)
    (k : Drains Q r t d f g) (v : ∀ j, (r j).Valid (L q j))
    (w : Wealth M) (a : 0 ≤ A.width)
    (P S : Plate p) (z : (bake A q).idx → Slip M i) :
    ∃ e : Slip M i, e.Valid A ∧ ((p i).Free (P.cut i e.root) →
      (p i).gap
        ((copper p A t f g).push (P.packet i (dough A) (fun _ => e))) (S.packet i _ z) ≤
      ∑ j, cellDebt P Q S A (L q j) e (r j) (z ((),j)) * (M.bench i).rank (W q j)) := by
  choose x y b h rxy using k
  obtain ⟨e,ve,co⟩ := slip_apart (p i)
    (fun j => (p i).eye.map (x j) - (p i).eye.map (y j) ≫ₐ t.app _) w a
  refine ⟨e,ve,fun free => ?_⟩
  erw [← (doughDial M i A).cord_cut m.bright, ← (bakeDial d u).cord_cut m.bright]
  refine (Lamp.gap_head_tail ..).trans (Finset.sum_le_sum fun j _ => ?_)
  erw [bake_copper u c (b j) (h j)]
  unfold cellDebt
  erw [← m.toGood.tariff]
  have ua := (u j).mono_left ve.principal.subset
  exact (p i).gap_mono (chase m free (co j) _ (r j).fee (rxy j)
    ⟨ua.mono_right (v j).principal.subset,rfl⟩ ⟨ua,rfl⟩
    (cat ve) (cat (v j)) (cat_left (v j) ua) (cat_right ve (u j)) ⟨u j,rfl⟩) _



theorem dough_price (m : (p i).Full) (P : Plate p) (A)
    (z : (dough A).idx → Slip M i) (e : Slip M i) :
    (p i).gap (P.packet i (dough A) z) (P.packet i _ (fun _ => e)) ≤
      (p i).gap (P.signed i A (z ((),()))) (P.signed i A e) := by
  let d := doughDial M i A
  erw [← d.cord_cut m.bright, ← d.cord_cut m.bright]
  let c := d.cord (p i)
  have g (U : (p i).Cut (M.V i A ⊗ₒ tUnit _)) :
      c.cut (fun _ => U) = (c.incl ()).push U :=
    le_antisymm (c.cut_le.mpr fun | () => le_rfl) ((c.cut_le (U:=fun _ => U)).mp le_rfl ())
  erw [g ((p i).wr (P.signed i A (z ((),()))) (tUnit _)),g]
  refine (Lamp.gap_push ..).trans ?_
  erw [m.toGood.tariff,Bench.rank_unit,mul_one]

theorem sum_push_le {D : Ac.{0}} [Abel D] {X Y} (f g : Mor X Y) (U : Sb (C:=D) X) :
    (f+g).push U ≤ f.push U ⊔ g.push U := by
  let V := f.push U ⊔ g.push U
  have h (k : Mor X Y) : k.push U ≤ V ↔ (U.incl ≫ₐ k) ≫ₐ V.proj = 0 := by
    rw [← Mor.range_le_ker_iff,Mor.range_seq,U.range_incl,V.ker_proj]
  exact (h _).mpr (by rw [Mor.seq_add,Mor.add_seq,(h f).mp le_sup_left,(h g).mp le_sup_right,
    add_zero])

theorem silver_gap (P S : Plate p)
    (z : (bake A q).idx → Slip M i) (e : Slip M i) :
    let U := P.packet i (dough A) (fun _ => e)
    let V := S.packet i _ z
    (p i).gap ((silver p A f).push U) V ≤
      (p i).gap ((copper p A t f g).push U) V +
      (p i).gap ((t.app _).push ((silver p A g).push U)) V := by
  dsimp only
  erw [← Mor.seq_push]
  refine le_trans ?_ (Lamp.gap_join_pair ..)
  refine Lamp.gap_mono _ ?_ _
  nth_rw 1 [← sub_add_cancel (silver p A f) (silver p A g ≫ₐ t.app _)]
  exact sum_push_le ..

end Tariff

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
