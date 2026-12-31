module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Stock.PlainWrap

/-!
# Credit

Lower-bound insertion by retained-image price. Thus retained-image price
itself does not drop except by the gate toll.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

namespace Lagoon
open Supply Vacuum Finset Filter Dust
open scoped Topology

open Insert
open scoped Ac

variable {N : Ac.{0}} [Tensor N]

def credit (c : Cost N) (w : Weave N Badge) (a : Cell Badge) :=
  c.cost (w.retain a)

variable {c : Cost N} {w : Weave N Badge} {F : Badges} (h : Stock F c w)
variable {a b d : Cell Badge}

include h

lemma credit_le : credit c w a ≤ c.rank (w.v a) :=
  h.workshop.cost_src ..

lemma credit_plain (m : a.Fits F) (e : a.G = ∅) : credit c w a = c.rank (w.v a) := by
  simpa [credit] using (h.workshop.cost_post (aid _) (h.retain_iso m e)).trans
    (h.workshop.cost_aid _)

lemma cash (j : Join a b d) (m : d.Fits F)
    (v : Spigot (w.v b)) (r : c.rank v.carrier = 1) :
    credit c w a - c.loss (w.gate a.A b v) ≤ credit c w d ∧
    Tall c (w.mult a b d) (credit c w a - c.loss (w.gate a.A b v)) := by
  let u := one (w.mul a b d) (v.val ≫ₐ w.retain b ▷ₐ _)
  have k : w.retain a ▷ₐ _ ≫ₐ u =
      one (w.mult a b d) v.val ≫ₐ w.retain d ▷ₐ _ := by
    erw [one_post, h.compat j m, one_left, one_push, ←Mor.seq_assoc, wl_seq_wr]
  have meter := h.workshop.toMeter
  have l : c.loss u = c.loss (w.gate a.A b v) := by
    let e := h.valid.rotor.strong.mul_iso j.2 m.grains
    refine (loss_speaker meter (h.light _ (j.2.left.trans m.grains))
      (w.b.mul _ _ d.A) e.iso v.val (w.retain b)).trans ?_
    rw [←j.1.eq]
    rfl
  have q := meter.cost_seq (w.retain a ▷ₐ _) u
  rw [k,l,meter.cost_wr,r,mul_one] at q
  refine ⟨q.trans ?_,v,r,q.trans (meter.cost_seq_l ..)⟩
  apply (meter.cost_seq_r ..).trans
  rw [meter.cost_wr,r,mul_one]
  exact le_rfl

end Lagoon
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

