module

public import OAI.NumberTheory.ShaFiniteness.Activation.Canvas
public import OAI.NumberTheory.ShaFiniteness.Activation.Primer
public import OAI.NumberTheory.ShaFiniteness.FS.Transport

/-!
# The seed in the activation slot
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.Scene

open OAI.NumberTheory.RankCircuits EC Jets Param Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)

lemma exposes_raw (x : c.S.State) :
    c.S.Exposes c.slot (c.S.rawFlag x) (c.showFlag x) := by
  refine FS.exposes_of (fun t => ?_) (fun t => ?_)
  · rw [c.S.cut_rawFlag]; exact c.S.good _
  · rw [c.S.cut_rawFlag]; exact c.cut_show ..

lemma exposes_f {α : Type} (r : TapeBits → α) :
    c.S.Exposes c.slot (c.S.raw.f u r) (c.showFlag (c.S.meter.f u r)) := by
  have e : c.S.raw.f u r = c.S.rawFlag (c.S.meter.f u r) := by
    rw [Meter.f, c.S.read_raw]
    exact (c.S.states.embed.toPush.push_dil _ _).symm
  rw [e]; exact c.exposes_raw _

lemma transported_route {x : d.script.Br → F c.S.tape.Cut} {X : c.Flag}
    (h : c.S.Transport c.slot x X) (g : d.script.Br → Gate) :
    c.S.Transport c.slot (fun σ => warp (c.S.tape.act (Op.gate (g σ))) (x σ))
      (c.P.route g X) :=
  h.warped (d.script.rat_gates g) (fun _ => c.S.tape.act_gate_bijective _)
    (c.P.gates_bijective g)

lemma slot_sum_le {f : d.script.Br → ℝ} {C : ℝ} (h : ∀ σ, f σ ≤ C) :
    c.slot.val.width / d.script.g * ∑ σ, f σ ≤ scale c.q * 0.1 * C := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ => h σ))
    (div_nonneg c.slot.val.width_pos.le d.script.g_pos.le)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, d.script.card_br,
    ← mul_assoc, div_mul_cancel₀ _ d.script.g_pos.ne']
  change (actSlot c.q).width * _ ≤ _
  rw [actSlot_width]

variable {c} {w : Workshop d (scale c.q)} {J : ArchKit d.arena}
variable {y : F c.S.tape.Cut} {Y : c.Flag}
variable (p : Arch.Seed c.S.tape c.S.raw J w c.l y) (h : c.S.Exposes c.slot y Y)
include p h

lemma correlation :
    (actSlot c.q).width ≤ pair (clip Y (-C0) C0) (c.showFlag (c.S.meter.f u c.l.y)) := by
  rw [(h.clip ..).pairwise (c.exposes_f _)]
  exact le_mul_of_one_le_right (actSlot c.q).width_pos.le p.correlation


lemma pulse [PriceTheory] (T : c.Tensor) : c.Pulse Y where
  size_sq := by
    rw [← pair_self, h.pairwise h, pair_self]
    change (actSlot c.q).width * _ ≤ _
    rw [actSlot_width]
    have := size_nonneg y
    have := p.size_Y
    money
  fixed g hg := by
    have e (σ) : warp (c.S.tape.act (Op.gate (g σ))) y = y :=
      warp_eq fun t => (p.recipe_Y t).stable_gate (c.S.calibrated T.tensor)
        (hg σ) (Finset.disjoint_coe.mpr c.l.disj)
    have hh := c.transported_route h g
    simp only [e] at hh
    exact hh.unique h
  ortho hx := by
    refine Uncolored.flag (I := c.l.y.bits) (fun t => ?_) (.ch hx)
    rw [h.shows]
    exact uncolored_recipe T c.l.disj (p.recipe_Y t)
  absorb v a := by
    have k := h.cadd (c.exposes_f (c.tag v ∘ c.l.mark))
    let g (σ) := c.l.shift (a σ ∘ c.tag v)
    refine ((c.transported_route k g).dist_sq_eq k).trans_le ?_
    refine (c.slot_sum_le (C := (Arch.fog u)^2) (fun σ => ?_)).trans (by money)
    rw [← (c.S.calibrated T.tensor).act]
    exact pow_le_pow_left₀ dist_nonneg
      (p.absorb (c.tag v) (c.balanced v) (a σ)) _

end OAI.NumberTheory.ShaFiniteness.Activation.Scene
