module

import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.Posture.Pen
import OAI.NumberTheory.Langlands.LatticeModifications.Payload.Paint
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.NorthWind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CableLoss
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ink

/-!
Ink row
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I J K : Type} {M : Machine I} {i : I}

namespace Dial

variable {p q : Pkt (M.N i) Grade}
variable {Y D : J → Tokens} {A : Tokens} {X : M.N i}
variable (a : Dial M i p Y (fun _ => X)) (b : Dial M i q (fun _ : Unit => A) (fun _ => X))

def RowInk (f : Mat (M.R i) (M.bench i).A p q) (v : ∀ j, EntryCoin M i (D j)) :=
  ∀ j, (a.pos j).Writes (b.pos ()) (h := deg (D j))
    (Payload.carry (M.bench i).A (v j) X) (f.at (a.idx j) (b.idx ()))

private theorem supports_rg {s t X Y} (u : Car (M.R i) (M.bench i).A s X Y)
    (e : s = t) {r} (h : (M.bench i).s.Supports r u.arr) :
    (M.bench i).s.Supports r (u.regrade e).arr := by subst t; exact h

theorem rowInk {r} (v : ∀ j, EntryCoin M i (D j))
    (h : ∀ j, (M.bench i).s.Supports r (v j)) (g : ∀ j, deg (Y j) + deg (D j) = deg A) :
    ∃ f, a.RowInk b f v ∧ Hands M i r f := by
  let f : Mat (M.R i) (M.bench i).A p q :=
    Equiv.piCongrLeft (fun s => ∀ t, Ent _ _ (p.term s) (q.term t)) a.idx fun j =>
      onlyAt (b.idx ())
        (Posture.write (M.R i) (M.bench i).A (a.pos j) (b.pos ())
          (Payload.carry (M.bench i).A (v j) _) (g j))
  have w : a.RowInk b f v := fun j =>
    ⟨_,by dsimp only [Mat.at,f]; rw [Equiv.piCongrLeft_apply_apply, onlyAt,dite_eq_left rfl]⟩
  refine ⟨f,w,?_⟩
  intro j k
  obtain ⟨j,rfl⟩ := a.idx.surjective j
  obtain ⟨⟨⟩,rfl⟩ := b.idx.surjective k
  erw [(w j).eq, Posture.write]
  apply supports_rg
  erw [Posture.writeCar,Car.arr_mk]
  let S := (M.bench i).s
  exact (S.supports_passive ..).seq
    (((S.supports_passive ..).seq ((h j).wr _)).seq (S.supports_passive ..))

variable {a b} [Fintype J] {f : Mat (M.R i) (M.bench i).A p q} {l : Lamp (M.bench i)}
variable {Z R : M.N i} {t : Coin (M.bench i) Z} {r : ReturnCoin (M.bench i) R}
variable {v : ∀ j, Mor Z (M.V i (D j) ⊗ₒ R)}

set_option backward.isDefEq.respectTransparency.types false in
theorem RowInk.loss (hp : l.Good) (ht : t.IsIso) (hr : r.IsIso)
    (w : a.RowInk b f (fun j => cash (v j) t r))
    (s : Pkt (M.N i) Grade)
    (h : ∀ k, deg (word (s.term k)) = (s.term k).g)
    (d : ∀ k, Disjoint A (word (s.term k))) :
    l.ν (l.eye.map (M.fire i (f.wr s))).ker.obj =
      ∑ k, l.unit * l.cost.loss (Insert.row (fun j =>
        (M.book i).mul (word (s.term k) ∪ Y j) (D j) (word (s.term k) ∪ A)) v) *
        (M.bench i).rank (X ⊗ₒ (s.term k).aux) := by
  let c := basic (M := M) h
  let W k := word (s.term k)
  have da (k) : deg A + deg (W k) = deg (W k ∪ A) :=
    (add_comm ..).trans (deg_union (d k).symm).symm
  have dy (j k) : deg (Y j) + deg (W k) = deg (W k ∪ Y j) := by
    have ss : Y j ⊆ A := (deg_cat (w j).gain).left
    exact (add_comm ..).trans (deg_union ((d k).symm.mono_right ss)).symm
  let x := a.mul c (C := fun jk => W jk.2 ∪ Y jk.1) dy
  let y := b.mul c (C := fun jk => W jk.2 ∪ A) fun _ => da
  refine Lamp.spend_rows hp ht hr (X := fun kj => M.V i (W kj.1 ∪ Y kj.2))
    (Z := fun k => M.V i (W k ∪ A))
    _ _ _ _ (((x.cable.map _).reindex (Equiv.prodComm ..)))
    ((y.cable.map _).reindex (Equiv.punitProd _).symm) ?_ ?_
  · intro k j
    refine (x.cell y (f.wr s) (j,k) ((),k)).trans ?_
    dsimp only [entry,x,y,mul,Equiv.coe_fn_mk]
    rw [Mat.wr_same]
    have e := (w j).wr (c.pos k) (dy j k) (da k)
    erw [Payload.wr_carry] at e
    erw [e.read,Payload.act_carry]
    rw [Machine.bookMul e.gain]
    rfl
  · intro k j k' ne
    refine (x.cell y (f.wr s) (j,k) ((),k')).trans ?_
    dsimp only [entry,x,y,mul,Equiv.coe_fn_mk]
    rw [Mat.wr_ne _ _ _ _ (c.idx.injective.ne ne),Posture.read,Ent.eval_zero]
    simp
    rfl

end Dial

open Insert Splice

private def pileDial [Fintype J] (Y : J → Tokens) (k : J → ℕ) (X : M.N i) :
    Dial M i (pile M i Y k X) (fun jk : (j : J) × Fin (k j) => Y jk.1) (fun _ => X) where
  idx := number k
  pos jk := ⟨by simp [pile], .refl _⟩

theorem spliceKit : SpliceKit where
  paper M i J _ Y D k A X r S H G := by
    let B := M.bench i
    let P (j) := M.V i (D j)
    obtain ⟨v,hv⟩ := S (bipro fun jk : (j : J) × Fin (k j) => P jk.1)
    have e : B.rank (tUnit B.N ⊗ₒ v.carrier) = 1 := by
      rw [B.rank_tensor,B.rank_unit,one_mul]; exact hv.rank
    obtain ⟨a,ha⟩ := B.iso_bank H (B.rank_unit.trans hv.rank.symm)
    obtain ⟨b,hb⟩ := B.iso_bank H (e.trans B.rank_unit.symm)
    let y : Dial M i (.single ⟨deg A,X⟩) (fun _ : Unit => A) (fun _ => X) :=
      ⟨.refl _, fun _ => ⟨rfl,.refl _⟩⟩
    let z j := (tRUnit (P j)).inv
    obtain ⟨f,w,m⟩ := (pileDial Y k X).rowInk y (D := fun jk => D jk.1)
      (fun jk => cash (through (z jk.1) (leg v jk)) a.hom b.hom)
      (fun _ => ha.seq ((B.s.supports_passive ..).seq
        ((hb.wl _).seq (B.s.supports_passive ..)))) (fun _ => G _)
    refine ⟨f,m,?_⟩
    intro p hp c t h
    rw [w.loss hp.toGood a.hom_isIso b.hom_isIso t (fun j => (h j).1) (fun j => (h j).2.1),
      heft, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_assoc (p.unit * c), ← (M.bench i).rank_tensor]
    apply mul_le_mul_of_nonneg_right _ (Bench.rank_nonneg ..)
    apply mul_le_mul_of_nonneg_left _ hp.unit_pos.le
    exact (h j).2.2 z B.rank_unit (fun _ => .inl ⟨_,(tRUnit _).hom_inv⟩) v hv

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
