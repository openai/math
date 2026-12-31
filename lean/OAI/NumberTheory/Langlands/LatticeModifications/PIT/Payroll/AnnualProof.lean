module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Annual
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Mix
import OAI.NumberTheory.Langlands.LatticeModifications.Lapel
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.Bipro

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I J : Type} {M : Machine I} {p : Lamps M} {i : I} {n : ℕ}


variable {a b : Batch M.N} {E : J → Battery M} {X : J → M.N i}

private abbrev Podium (a : Batch M.N) (i) (E : J → Battery M) (X : J → M.N i) (A : J → Tokens) :=
  Dial M i (a i) A (fun j => E j i ⊗ₒ X j)

variable [Fintype J] {A B : J → Tokens}

private lemma stitch_cut (d : Podium a i E X A) (l : (p i).Full) (w : (p i).eye.Power)
    (R : Receipts M a) (P : Plate p) :
    (d.lapel w).Cut (fun j => P.signedWr i (A j) (R i (d.idx j)) (E j i)) (P.claim R i) :=
  d.lapel_cut w l.toGood.bright P (R i)

private lemma stitch_arr (d : Podium a i E X A) (e : Podium b i E X B)
    {g : Tape M a b} (off : Stripe g d.idx e.idx) (w : (p i).eye.Power)
    {Y : J → I → Tokens} (f : ∀ j, Op (Y j) (E j))
    (ok : ∀ j, (d.pos j).Writes (e.pos j) (h := deg (Y j i))
      (Payload.wr (M.bench i).A ((f j).val i) (X j))
      ((g.val i).at (d.idx j) (e.idx j))) :
    (d.lapel w).Arrow (e.lapel w)
      (fun j => (f j).spin p i (A j) (B j)) (g.map p i) :=
  Dial.Writes.lapel (D := fun j => Y j i) (f := fun j => (f j).val i) (h := g.val i)
    ⟨ok,off _ _⟩ w

lemma annual (p : Lamps M) : Annual p where
  edge := by
    intro J jfin i a b g s t P Q R T w c l off h
    choose Y E f X A B play fee price using h
    choose u v ok using play
    let d : Podium a i E X A := ⟨s,u⟩
    let e : Podium b i E X B := ⟨t,v⟩
    obtain ⟨z⟩ := l.runs
    rw [← funext fee,← funext price]
    exact mix l (((stitch_arr d e off z f ok).push (stitch_cut d l z R P)).defect_iso
      (stitch_cut e l z T Q))
  cube := by
    intro J jfin i n a g s P Q R k w c l off h
    choose Y E f X A play fee price using h
    choose u ok using play
    let d (v) : Podium (a v) i E X (fun j => A j v) := ⟨s v,fun j => u j v⟩
    obtain ⟨z⟩ := l.runs
    rw [← funext fee,← funext price]
    exact mix l
      (Fuse.Seam.gap_iso
        (fun v => (d v).lapel z)
        (fun v t e => stitch_arr (d v) (d t) (off v t e) z
          (fun j => f j e.step.choose) (fun j => ok j v t e))
        (fun v => stitch_cut (d v) l z (R v) (P v))
        (fun v => stitch_cut (d v) l z (R v) (Q v)) k)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
