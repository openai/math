module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.LiftTall
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.PullTrim

/-!
# Shifting a single insertion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


open scoped Ac
open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert

variable {N : Ac.{0}} [Tensor N] {X X' Y Y' Z Z' D E A B : N}

variable {c : Cost N} {t : Option ℝ} {e e' : ℝ} {f : Mor (X ⊗ₒ Y) Z}
  {z : Mor (Z ⊗ₒ D) (Z' ⊗ₒ D)}

lemma Left.single (m : c.Meter) {g : Mor (X' ⊗ₒ Y) Z'}
    (k : Left f g z) (rD : c.rank D = 1) (h : Single c f t e)
    (l : e + c.loss z + (c.rank X' - c.rank X) ≤ e') :
    Single c g t e' := by
  intro E P p rE kp v hv
  have b := h p rE kp v hv
  rw [Cost.loss,m.rank_tensor,hv.rank,mul_one] at b ⊢
  have a := k.cost m (through p v.val) (by rw [m.rank_tensor,hv.rank,rE,mul_one]) rD
  linarith

lemma epi_through (m : c.Meter) {p : Mor X (Y ⊗ₒ E)} (k : OK c none p)
    (a : Mor A (Y ⊗ₒ E ⊗ₒ B)) : ∃ g, c.Agree a (feed p g) := by
  rcases k with ⟨q,h⟩ | ⟨_,h,_⟩
  swap; · cases h
  refine ⟨a ≫ₐ (tAssoc ..).inv ≫ₐ q ▷ₐ _, Cost.Agree.of_eq m ?_⟩
  rw [feed,Mor.seq_assoc,Mor.seq_assoc,←Mor.seq_assoc (q ▷ₐ B),
      ← wr_seq,h,tMap_aid,Mor.aid_seq,IsoA.inv_hom,Mor.seq_aid]

variable [RotorKit.{0,0}]

lemma High.single (m : c.Meter) (h : High c f e) : Single c f none e := by
  intro E P p rE kp v hv
  obtain ⟨u,r,h⟩ := h
  have a := m.dominates_one hv f p (prependLeg u.val E)
    (by rw [m.rank_tensor,r,rE,mul_one]) r (epi_through m kp _)
  rw [pad_cost m _ _ rE] at a
  rw [Cost.loss,m.rank_tensor,r,mul_one] at h
  rw [Cost.loss,m.rank_tensor,hv.rank,mul_one]
  linarith

lemma Right.single (hw : c.Workshop) {g : Mor (X ⊗ₒ Y') Z'}
    (k : Right f g z) (rD : c.rank D = 1) (h : Single c f t e)
    (l : e + c.loss z ≤ e') :
    Single c g t e' := by
  intro E P p rE kp v hv
  have m := hw.toMeter
  obtain ⟨y,k⟩ := k
  obtain ⟨H,Q,q,a,rH,d,kq⟩ := ok_pull hw (y ▷ₐ E)
    (ok_post m (ok_wr m kp rD) (flip ..))
  obtain ⟨u,hu⟩ := hw.supply Q
  have s := h _ (by rw [m.rank_tensor,m.rank_tensor,rD,rE,rH,mul_one,mul_one])
    (ok_post m kq (reopen ..)) u hu
  have d₁ := m.dominates_one hv g p _ hu.rank
    (by rw [m.rank_tensor, m.rank_tensor,rD,rH,hu.rank,mul_one,mul_one])
    (through_new m y d u)
  rw [turn_cost m] at d₁

  have d₂ := (right_cost m k (newOut q u)
    (by rw [m.rank_tensor,m.rank_tensor,rE,rH,hu.rank,mul_one,mul_one])).trans d₁
  rw [newOut,turn_cost m] at d₂
  rw [Cost.loss,m.rank_tensor,hu.rank,mul_one] at s
  rw [Cost.loss,m.rank_tensor,hv.rank,mul_one]
  linarith


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
