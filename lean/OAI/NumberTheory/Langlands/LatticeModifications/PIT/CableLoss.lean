module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Loss
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MixerLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
Row-loss accounting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac
open Supply

variable {I J : Type} [Fintype I] [Fintype J]

namespace Cable

variable {C : Ac.{0}}
variable {x y : C} {X Y : I → C} {W : I × J → C}

def roll (a : Cable W x) (c : ∀ i, Cable (fun j => W (i,j)) (X i)) : Cable X x :=
  (bp X).out (((bp X).prod c).iso a)

theorem roll_incl (a : Cable W x) (c : ∀ i, Cable (fun j => W (i,j)) (X i)) (i j) :
    (c i).incl j ≫ₐ (a.roll c).incl i = a.incl (i,j) := by
  simp only [roll,out,← Mor.seq_assoc]
  exact ((bp X).prod c).incl_compare a (i,j)

variable [Abel C] (a : Cable X x) (b : Cable Y y)

def sliceSub (U : ∀ i, Sb (X i)) (V : Sb x)
    (hi : ∀ i, (a.incl i).push (U i) ≤ V)
    (hp : ∀ i, (a.proj i).push V ≤ U i) : Cable (fun i => (U i).obj) V.obj where
  incl i := V.lift ((U i).incl ≫ₐ a.incl i) (by rw [Mor.range_seq, Sb.range_incl]; exact hi i)
  proj i := (U i).lift (V.incl ≫ₐ a.proj i) (by rw [Mor.range_seq, Sb.range_incl]; exact hp i)
  diag i := (U i).incl_monic.cancel.mp (by
    rw [Mor.seq_assoc, Sb.lift_incl, ← Mor.seq_assoc, Sb.lift_incl,
      Mor.seq_assoc, a.diag,Mor.seq_aid,Mor.aid_seq])
  off {i j} ne := (U j).incl_monic.cancel.mp (by
    rw [Mor.seq_assoc,Sb.lift_incl, ← Mor.seq_assoc, Sb.lift_incl,
      Mor.seq_assoc,a.off ne,Mor.seq_zero,Mor.zero_seq])
  total := V.incl_monic.cancel.mp (by
    simp only [Mor.sum_seq,Mor.seq_assoc,Sb.lift_incl,
      ← Mor.seq_assoc _ (Sb.incl _),Mor.seq_assoc V.incl,
      ← Mor.seq_sum,a.total]
    simp)

def kernelCable (f : ∀ i, Mor (X i) (Y i)) (g : Mor x y)
    (h : ∀ i, a.incl i ≫ₐ g = f i ≫ₐ b.incl i) :
    Cable (fun i => (f i).ker.obj) g.ker.obj :=
  a.sliceSub _ _
    (fun i => by rw [Mor.push_le_iff,← Mor.ker_seq,h]; exact Mor.ker_le_seq ..)
    (fun i => by rw [Mor.push_le_iff,← Mor.ker_seq,← ((a.proj_iff b f g).mpr h i)]
                 exact Mor.ker_le_seq ..)

end Cable

variable {B : Bench} {p : Lamp B}

namespace Lamp

theorem loss_roll_rows {W : I × J → B.N} {X Y : I → B.N} {x y : B.N}
    (a : Cable (fun k => B.F (W k)) (B.F x))
    (b : Cable (fun i => B.F (Y i)) (B.F y))
    (c : ∀ i, Cable (fun j => B.F (W (i,j))) (B.F (X i)))
    (g : ∀ i, B.Arr (X i) (Y i)) (f : B.Arr x y)
    (on : ∀ i j, a.incl (i,j) ≫ₐ f ≫ₐ b.proj i = (c i).incl j ≫ₐ g i)
    (off : ∀ i j k, i ≠ k → a.incl (i,j) ≫ₐ f ≫ₐ b.proj k = 0) :
    p.ν (p.eye.map f).ker.obj = ∑ i, p.ν (p.eye.map (g i)).ker.obj := by
  refine ν_cable <| ((a.roll c).map p.eye.view).kernelCable (b.map p.eye.view) (fun i => p.eye.map (g i))
    (p.eye.map f) ?_
  intro i
  dsimp only [Cable.map]
  change p.eye.map _ ≫ₐ p.eye.map _ = p.eye.map _ ≫ₐ p.eye.map _
  rw [← p.eye.map_seq,← p.eye.map_seq]
  congr 1
  refine (c i).ext_out fun j => b.ext_in fun k => ?_
  rw [← Mor.seq_assoc, a.roll_incl c,Mor.seq_assoc,Mor.seq_assoc,Mor.seq_assoc]
  obtain rfl|ne := eq_or_ne i k
  · rw [b.diag, Mor.seq_aid,on]
  · rw [b.off ne, off _ _ _ ne,Mor.seq_zero,Mor.seq_zero]

private theorem wr_iso {X Y : B.N} {f : B.Arr X Y} (hf : f.IsIso) (Z : B.N) :
    (B.A.wr f Z).IsIso := by
  obtain ⟨g,h,k⟩ := hf
  exact ⟨B.A.wr g Z, by rw [← B.A.wr_seq,h,B.A.wr_aid],
    by rw [← B.A.wr_seq,k,B.A.wr_aid]⟩

theorem spend_rows {X : I × J → B.N} {Y : J → B.N} {Z : I → B.N} {D E x y : B.N}
    (hp : p.Good)
    {t : Coin B D} {r : ReturnCoin B E} (ht : t.IsIso) (hr : r.IsIso)
    (m : ∀ i j, Mor (X (i,j) ⊗ₒ Y j) (Z i)) (v : ∀ j, Mor D (Y j ⊗ₒ E))
    (A : I → B.N) (f : B.Arr x y)
    (a : Cable (fun k => B.F (X k ⊗ₒ A k.1)) (B.F x))
    (b : Cable (fun i => B.F (Z i ⊗ₒ A i)) (B.F y))
    (on : ∀ i j, a.incl (i,j) ≫ₐ f ≫ₐ b.proj i =
      B.A.wr (spend (m i j) (cash (v j) t r)) (A i))
    (off : ∀ i j k, i ≠ k → a.incl (i,j) ≫ₐ f ≫ₐ b.proj k = 0) :
    p.ν (p.eye.map f).ker.obj =
      ∑ i, p.unit * p.cost.loss (Insert.row (m i) v) * B.rank (A i) := by
  let c (i : I) : Cable (fun j => B.F (X (i,j) ⊗ₒ A i))
      (B.F ((bipro fun j => X (i,j) ⊗ₒ D) ⊗ₒ A i)) :=
    (((Cable.bp _).map (tRight (A i))).map B.F).via fun j =>
      (wr_iso (pocket_iso _ ht) _).iso
  let g (i : I) := B.A.wr (B.F.map (Insert.row (m i) v) ≫ₐ redeem _ r) (A i)
  have diag (i j) : a.incl (i,j) ≫ₐ f ≫ₐ b.proj i = (c i).incl j ≫ₐ g i := by
    rw [on, spend_cash]
    change _ = (B.A.wr (pocket _ t) (A i) ≫ₐ B.F.map ((bipro.incl (fun j => X (i,j) ⊗ₒ D) j) ▷ₐ A i)) ≫ₐ B.A.wr _ (A i)
    rw [← B.A.wr_passive, ← B.A.wr_seq, ← B.A.wr_seq,Mor.seq_assoc,
      ← Mor.seq_assoc (B.F.map (bipro.incl ..)), ← B.F.map_seq, Insert.row,bipro.incl_desc]
  rw [loss_roll_rows a b c g f diag off]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp.ν_ker_wr, hp.ν_ker, hp.short_seq_iso _ (redeem_iso _ hr), ← hp.ν_ker, hp.ν_loss]

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
