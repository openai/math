module

public import OAI.NumberTheory.ShaAV.SF.Activation.Canvas
public import OAI.NumberTheory.ShaAV.SF.Activation.Primer
public import OAI.NumberTheory.ShaFiniteness.FS.Transport

/- Modified from ShaFiniteness.Activation.Display; see also credits in ShaFiniteness. -/

/-!
# The seed in the activation slot
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

lemma exposes_raw (x : c.S.State) :
    c.S.Exposes c.slot (c.S.rawFlag x) (c.showFlag x) := by
  refine FS.exposes_of (fun t => ?_) (fun t => ?_)
  · rw [c.S.cut_rawFlag]; exact c.S.good _
  · rw [c.S.cut_rawFlag]; exact c.cut_show ..

lemma exposes_f {α : Type} (r : TapeBits → α) :
    c.S.Exposes c.slot (c.S.raw.f u.base r) (c.showFlag (c.S.meter.f u.base r)) := by
  have e : c.S.raw.f u.base r = c.S.rawFlag (c.S.meter.f u.base r) := by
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

variable {c} {w : WorkshopV d (scale c.q)} {J : ArchKitV d.arena}
variable {y : F c.S.tape.Cut} {Y : c.Flag}
variable (p : Arch.SeedV c.S.tape c.S.raw J w c.l y) (h : c.S.Exposes c.slot y Y)
include p h

private lemma pair_dummy [PriceTheory] (T : c.Tensor) :
    pair (clip y (-C0) C0) (c.S.raw.f u.base c.l.dummy) = 0 := by
  apply (mul_eq_zero.mp (show c.slot.val.width * _ = 0 from ?_)).resolve_left
    c.slot.val.width_pos.ne'
  rw [← (h.clip ..).pairwise (c.exposes_f _)]
  refine Uncolored.flag (I := c.l.y.bits) (fun t => ?_)
    (.ch (c.S.meter.ch_f _ c.l.dummy.balanced c.l.dummy.dep))
  rw [cut_clip]
  split_ifs
  · exact .top
  · rw [h.shows]
    exact uncolored_recipe T c.l.dummy_disjoint_y.symm (p.recipe_Y t)
  · exact .bot

open Classical in
private lemma pair_perm [PriceTheory] (T : c.Tensor) (σ : d.script.Br) :
    (if σ ∈ d.arena.active then (1 : ℝ) else 0) ≤
      pair (warp (c.S.tape.act (Op.gate (permV d c.l σ))) (clip y (-C0) C0))
        (c.S.raw.f u.base c.l.y) := by
  have eq (r : Reg u.Γ) (hk : ∀ x z, r x = r z ↔
      c.l.y (permV d c.l σ x) = c.l.y (permV d c.l σ z)) :
      warp (c.S.tape.act (Op.gate (permV d c.l σ))) (c.S.raw.f u.base r) =
      c.S.raw.f u.base c.l.y := by
    rw [← (c.S.calibrated T.tensor).act]
    exact c.S.raw.act_f _ _ r.balanced c.l.y.balanced hk
  split
  · rename_i ha
    rw [← eq c.l.y (by simp [permV, ha]), pair_warp]
    exact p.correlation
  · rename_i ha
    rw [← eq c.l.dummy (by simp [permV, ha]), pair_warp, pair_dummy p h T]

/-- Even routing to dummy on inactive branches, we get enough pairing. -/
lemma correlation [PriceTheory] (T : c.Tensor) :
    (actSlot c.q).width / u.Y ≤
      pair (c.P.route (permV d c.l) (clip Y (-C0) C0)) (c.showFlag (c.S.meter.f u.base c.l.y)) := by
  classical
  rw [(c.transported_route (h.clip ..) _).pair_eq (c.exposes_f _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun σ _ => pair_perm p h T σ))
    (div_nonneg c.slot.val.width_pos.le d.script.g_pos.le))
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  have n : (Nat.card d.script.Br : ℝ) ≤ u.Y * (d.arena.active.card : ℝ) := d.arena.active_many
  rw [Nat.card_eq_fintype_card, d.script.card_br] at n
  change c.slot.val.width / _ ≤ _
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by money) d.script.g_pos, mul_assoc,
    mul_comm _ (u.Y : ℝ)]
  exact mul_le_mul_of_nonneg_left n c.slot.val.width_pos.le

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
    refine (c.slot_sum_le (C := (Arch.fogV u)^2) (fun σ => ?_)).trans (by money)
    rw [← (c.S.calibrated T.tensor).act]
    exact pow_le_pow_left₀ dist_nonneg
      (p.absorb (c.tag v) (c.balanced v) (a σ)) _

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
