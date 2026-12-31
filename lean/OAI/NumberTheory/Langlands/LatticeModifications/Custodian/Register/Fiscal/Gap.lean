module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Episode
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shift

/-!
# Official strips

The loss for scalar shifts in a fiscal register, in currency
units, is exactly the shift times the gross.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian
open Filter Mirror Epic
open scoped Ac Topology
open Pillar (addC Cash Orchard)

variable {I : Type} {U : UFrame I} {g : I → Gear}
  {X Y Z : Wire g} {σ : Type}

namespace Register
namespace Fiscal
variable {S : Type*} {p : Register U g S X} {r : ℝ} (hf : p.Fiscal r)

include hf

lemma gap_pre_eq (E F : Plate g X) :
    ∀ᶠ i in U.f, gap (p.pre E i) (p.pre F i) = gap (E i) (F i) := by
  filter_upwards [hf.epi] with i hi
  change gap (((g i).c.ev.map (p.send i)).pull _) (((g i).c.ev.map (p.send i)).pull _) = _
  rw [←Mor.gap_gc, hi.push_pull]

lemma loss {E F : Plate g X} {a b : S → ℝ} (ha : p.crate.Room a) (hb : p.crate.Room b)
    (hle : a ≤ b) (he : p.Full a E) (hf' : p.Full b F) :
    p.money.pays (fun i => gap (E i) (F i)) (p.crate.value b - p.crate.value a) := by
  have h := Epic.Crate.Full.gap he hf' hf.special.healthy ha hb hle
  apply Tendsto.congr' _ h
  filter_upwards [hf.gap_pre_eq E F] with i hi
  rw [hi]; rfl

lemma shiftLoss {E F : Plate g X} {a : S → ℝ} {h : ℝ} (hh : p.crate.Deep h)
    (ha : 0 ≤ a) (hb : p.crate.Room (addC a h))
    (he : p.Full a E) (hf' : p.Full (addC a h) F) :
    p.money.pays (fun i => gap (E i) (F i)) (h * r) := by
  have le : a ≤ addC a h := fun _ => le_add_of_nonneg_right hh.1
  have ra : p.crate.Room a := by
    obtain ⟨-, d, hd, l⟩ := hb
    exact ⟨ha, d, hd, fun s => (le s).trans (l s)⟩
  have e : p.crate.value (addC a h) = _ := hf.special.value_shift ra hh hb
  simpa only [e, add_sub_cancel_left]
    using hf.loss ra hb le he hf'

end Fiscal

lemma Fiscal.pay_strip {O : Orchard σ} {p : Register U g O.S X} {x}
    (hf : p.Fiscal (O.gross x)) (hs : O.Sound)
    {E F : Plate g X} {a : O.Fee} {h : ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hb : p.crate.Room (addC a h))
    (he : p.Full a E) (hf' : p.Full (addC a h) F) :
    p.money.pays (fun i => gap (E i) (F i)) (h * O.gross x) := by
  rcases isEmpty_or_nonempty O.S with hem | ⟨⟨s⟩⟩
  · have e : h * O.gross x = 0 := by
      have z := hs.pay_shift O.costs.zero_mem x h
      rw [(show addC (0 : O.Fee) h = 0 by ext s; cases hem.false s), hs.pay_zero] at z
      exact (zero_add _).symm.trans z.symm
    rw [e]
    rw [show addC a h = a by ext s; cases hem.false s] at hb hf'
    simpa using hf.loss hb hb le_rfl he hf'
  exact hf.shiftLoss (by
    obtain ⟨-, d, hd, le⟩ := hb
    have hd' : h ≤ d := (le_add_of_nonneg_left (ha s)).trans (le s)
    exact ⟨hh, hd.2.mono fun i hi => le_trans
      (mul_le_mul_of_nonneg_left hd' (p.crate.stall i).width_pos.le) hi⟩) ha hb he hf'

end Register
end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
