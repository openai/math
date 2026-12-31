module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chest

import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Reel
import OAI.NumberTheory.Langlands.Sq.SqSquare
import OAI.CategoryTheory.Langlands.FBWin
import OAI.NumberTheory.Langlands.AF.SaturatedEmbedding

/-! A live chest has its bill, with a validating receipt. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT

variable {I : Type} {B : Machine I} {p : Lamps B}
variable {a b : Batch B.N}
variable [Serre.Available.{0}]

variable {A : Type}
variable {U : UFrame I} {d : WheelDial U p}

namespace Chest

open CategoryTheory.Langlands

variable {x : Chest A d a}

lemma Live.good (h : x.Live) : (x.vault.ports a).Good U := by
  refine ⟨?_,?_,?_⟩
  · change x.vault.cut U a true ≤ x.vault.cut U a false
    rw [← h.stable.low, ← h.stable.high]
    exact d.push_le_self _ _
  · change _ ≤ x.vault.cut U a true
    rw [← h.stable.low, Cabin.tail, h.stable.high, h.flat.valid.τ_W]
    exact le_rfl
  · have : (wheel U p).Finite (wire U p a) := h.flat.fin.iso h.stable.iso.iso
    exact (this.quot (Sb.proj_epic _)).sub (Sb.incl_monic _)

lemma Live.slot_epic (h : x.Live) : x.slot.Epic :=
  h.flat.slot_epic h.le _

lemma Live.seal (h : x.Live) : Nonempty x.Seal := by
  let q := Sq.span x.prism.m.incl x.slot x.prism.m.incl_monic h.slot_epic
  have hi : q.hi = x.prism.m := (Sq.span_hi ..).trans (Sb.range_incl _)
  have lo : q.lo = (d.τ d.W _).push x.prism.m := by
    have k : x.slot.ker = x.prism.m.incl.pull ((d.τ d.W _).push x.prism.m) := by
      rw [← h.flat.get_move_neg h.flat.valid.pos.le h.le]
      exact d.slot_ker (x.prism.M.layer (x.prism.M.move (-d.W)))
    rw [Sq.span_lo, k, Mor.push_pull, Sb.range_incl]
    exact inf_eq_left.mpr (d.push_le_self _ _)
  let e := h.stable.iso.iso
  have high : e.hom.push q.hi = h.good.sq.hi := by
    rw [hi,h.good.sq_hi]
    exact h.stable.high
  have low : e.hom.push q.lo = h.good.sq.lo := by
    rw [lo, ← Mor.seq_push, d.natural, Mor.seq_push, h.good.sq_lo]
    exact h.stable.low
  refine ⟨⟨h.good, q.iso _ e low high, fun r => ?_⟩⟩
  rw [spine, Mor.seq_apply]
  exact Sq.square_iso _ _ _ low high
    (show q.has _ _ from Sq.span_has.mpr ⟨r,rfl,rfl⟩)

variable [GeneralizedBooleanAlgebra A]

lemma Live.receipt (h : x.Live) (Ω : A) (j : ℚ) :
    Nonempty (x.Receipt Ω j) := by
  apply Classical.epsilon_spec (p := fun D => Nonempty (x.Witness Ω j D))
  obtain ⟨s⟩ := h.seal
  have hz : (wheel U p).depth (x.target Ω j) = 0 := by
    rw [← h.flat.valid.τ_W, ← d.incl_tau]
    have : tau d.W (x.targetD Ω j) = 0 := tau_win _
    rw [this, d.ι.map_zero]
  obtain ⟨Y,⟨e⟩⟩ := (amberPath (bulbs p)).exists_beam U
    (x.target Ω j) (d.short (x.targetD Ω j)).fin hz
  have full : (lamp U p).Full := (light_sat ..).full
  choose b hb using fun m => full (s.iso.inv ≫ₐ x.leg Ω j m ≫ₐ e.inv)
  refine ⟨⟨Y,b⟩, ⟨s, e.symm, fun m => ?_⟩⟩
  change _ = s.iso.hom ≫ₐ (lamp U p).map (b m)
  rw [hb, ← Mor.seq_assoc s.iso.hom s.iso.inv, s.iso.hom_inv, Mor.aid_seq]
  rfl

end Chest

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
