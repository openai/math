module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Panel
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block.Bid
public import OAI.NumberTheory.Langlands.DeskRun

/-!
# Initial energy
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open CategoryTheory.Langlands

open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    [TensorMeasured D] {W : Backstage C M} {f : TFun C D}
    {N J L S : Type} [Fintype N] [Fintype J] [Finite S]
variable [TensorExact C] [LinearOrder N] [Finite L] [LinearOrder L]
    [Recording.CanRead]
    {B : Book M J L} {q : Params}

open Recording Block Equiv

abbrev trays (f : TFun C D) (T : Script W N L) (X : S → C) (p : S → Perm N)
    (l : N → L) : S → Block W f N :=
  panel f X p (T.cells l)

section
variable (T : Script W N L) (X : S → C) (p : S → Perm N)

local notation "Z" l:max => sum (trays f T X p l)

omit [Abel M] [Measured D] [LengthComplete D] [TensorMeasured D] [TensorExact C]
  [LinearOrder N] [Finite L] [LinearOrder L] [CanRead] in
private lemma presented (l : N → L) (U : Sb (T.desk.block X l)) :
    (Z l).present U = f.biproCut U := by
  rw [Stage.present,frame_panel]
  rfl

variable [Fintype (N → L)]

omit [TensorMeasured D] in
private lemma free_slot
    (r : Regime W f B q) (ready : T.Ready) (zero : B.fixed q T.right = 0)
    (h : ∀ l, (Z l).Works B q)
    (U : Sb (bipro X)) (i : N) :
    (∑ l, (Z l).rent ((Z l).lift i) (B.fixed q) q.R ⊤) = 0 ∧ 0 ≤ ∑ l, (Z l).rent ((Z l).lift i) (B.fixed q) q.R (f.biproCut (T.desk.cut p l U)) := by
  obtain ⟨reader⟩ := CanRead.reading r.good T ready X p i
  have z (V : Sb (bipro X)) : ∑ l, B.fixed q (reader.cut l V).obj = 0 := by
    rw [reader.total (B.fixed q) (fun h => r.fixed.charge.add h), r.fixed.charge.scale, zero,mul_zero]
  constructor
  · apply Eq.trans _ (z ⊤)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [reader.top]
    exact ((h l).rest.paid i).sound.toll_top
  · apply le_trans (z U).symm.le
    refine Finset.sum_le_sum (fun l _ => ?_)
    have a : (Z l).project ((Z l).lift i) (reader.cut l U) = _ :=
      (presented T X p l _).trans (congrArg _ (reader.realizes l U))
    refine le_trans ?_ (((h l).rest.paid i).sound.offer_le _ (reader.cut l U))
    rw [offer,a]
    rw [rdist_self,mul_zero,sub_zero]
    exact le_rfl

variable {F : Score (Sb (bipro fun s => f (X s)))}

open Finset

private lemma opening_collect
    (r : Regime W f B q) (ready : T.Ready) (zero : B.fixed q T.right = 0)
    (h : ∀ l, (Z l).Works B q)
    (lift : ∀ t, ∃ U, f.biproCut U = F.ge t)
    (bound : ∀ l, (T.desk.run f p F l).Bounded) :
    0 ≤ ∑ l, collect ((Z l).base B q) (T.desk.run f p F l) := by
  have slot := free_slot T X p r ready zero h
  refine Ticket.zero.le
    (Ticket.sum (fun l => (h l).rest.priceReg.ticket (bound l).l2.l1)) ?_ ?_
  · simp_rw [(h _).rest.price_top]
    unfold fees
    rw [sum_comm]
    exact (sum_eq_zero (fun i _ => (slot ⊤ i).1)).symm
  · intro t
    obtain ⟨U,hU⟩ := lift t
    have cut := T.desk.run_lift f p F r.exact (T.ready_desk ready r.good) t U hU
    simp_rw [← cut]
    have z (l) : (Z l).barrier (q.R^8) (f.biproCut (T.desk.cut p l U)) = 0 := by
      rw [← presented T X p l]
      exact (h l).rest.barrier.toll_zero _
    unfold price
    simp only [z,zero_add]
    unfold fees
    rw [sum_comm]
    exact sum_nonneg (fun i _ => (slot U i).2)

theorem opening
    (r : Regime W f B q) (ready : T.Ready) (zero : B.fixed q T.right = 0)
    (h : ∀ l, (Z l).Works B q)
    (lift : ∀ t, ∃ U, f.biproCut U = F.ge t)
    (bound : ∀ l, (T.desk.run f p F l).Bounded)
    (law : FinLaw (N → L)) {mass} (hp : 0 < mass)
    (weight : ∀ l, len D (Z l).out = mass * law l)
    (c : Cell f) :
    0 ≤ law.expect (fun l => (Z l).bid B q (T.desk.run f p F l) c) := by
  apply le_of_mul_le_mul_left _ hp
  rw [mul_zero,law.expect_univ,mul_sum]
  apply (opening_collect T X p r ready zero h lift bound).trans
  refine sum_le_sum (fun l _ => ?_)
  rw [← mul_assoc, ← weight l, ← Sb.rk_top]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((h l).gross_le_bid (bound l) c) (rk_nonneg _))
  exact le_of_eq ((h l).rest.priceReg.mass_gross _).symm

end
end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
