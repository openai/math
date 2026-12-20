module

public import OAI.NumberTheory.ShaFiniteness.Activation.Display
public import OAI.NumberTheory.ShaFiniteness.Activation.Pad
import OAI.NumberTheory.ShaFiniteness.FS.Exact

/-!
# Transferring the prepared flags; paying for the floored flag
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC Jets Param Stage OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable [TapeTheory] [FlagTheory.{1}]

namespace FS.Exposes

variable {D : Script} {S : FS D} {s : S.menu}
    {x : F S.tape.Cut} {X : F (S.slot s).obj.Cut}

lemma simple (h : S.Exposes s x X) (k : Simple x) : Simple X := by
  unfold Simple
  rw [show cut X = _ from funext h.shows]
  exact (k.image (S.view s)).subset (by rintro _ ⟨r,rfl⟩; exact ⟨_, ⟨r, rfl⟩, rfl⟩)

lemma cap (h : S.Exposes s x X) {a b : ℝ} (hab : a ≤ b) (k : InCap a b x) : InCap a b X := by
  have e : X = OAI.NumberTheory.HeckeWeil.AR.clip X a b :=
    h.unique (by have g := h.clip a b; rw [k.clip_eq] at g; exact g)
  rw [e]
  exact inCap_clip X hab


end FS.Exposes

namespace Activation.Scene

variable {E : Geo} {u : Param} {d : ActData E u} {c : Scene d}

lemma balance_view {x} (hx : c.S.Fine x) :
    c.critical.balance (c.S.view c.slot x) ≤ c.critical.mass + c.S.tape.ht x := by
  have h := c.S.valid_nil.price hx c.slot
  rw [c.S.tape.deg_nil, mul_neg] at h
  change -((actSlot c.q).nu * _) ≤ c.critical.price _ at h
  rw [WC.Bundle.balance, sub_eq_add_neg]
  exact add_le_add le_rfl ((neg_le.mp h).trans
    (mul_le_of_le_one_left hx.small.ht_nonneg ((actSlot_nu_bounds c.q).2.trans (by norm_num))))

lemma tally_balance {x : F c.S.tape.Cut} {X : c.Flag}
    (h : c.S.Exposes c.slot x X)
    (k : Simple x) (b : InCap (-C0) C0 x) (hx : ∀ r, c.S.Fine (cut x r)) :
    tally c.critical.balance X (-C0) C0 ≤ (C0 - -C0) * c.critical.mass +
      spread c.S.tape.ht x := by
  rw [k.spread_eq c.S.tape.ht_bot b, c.S.tape.ht_top, mul_zero, zero_add,
    ← tally_const x _ (by money)]
  unfold tally
  rw [← integral_add (k.integrableOn fun _ => c.critical.mass) (k.integrableOn _)]
  refine integral_mono ((h.simple k).integrableOn _) (k.integrableOn fun x => c.critical.mass + c.S.tape.ht x) ?_
  intro r
  dsimp only
  rw [h.shows]
  exact balance_view (hx r)


lemma exposes_offset (c : Scene d) (w : Workshop d (scale c.q)) (N : ℕ) [NeZero N] :
    c.S.Exposes c.slot (w.offset c.S.tape N) (c.offset w N) := by
  refine FS.exposes_of (fun t => ?_) (fun t => ?_)
  · rw [Workshop.offset, Tape.cut_offset, ← Obj.Hom.map_top]
    exact c.S.good_top.map (Op.rat_blocks ..)
  · rw [c.cut_offset, Workshop.offset, Tape.cut_offset, ← Obj.Hom.map_top,
      ← Obj.Hom.map_top, c.S.tie.view_map _ c.S.good_top (Op.rat_blocks ..), c.S.view_top]


lemma mount [PriceTheory] {w : Workshop d (scale c.q)} {J : ArchKit d.arena}
    {N : ℕ} [NeZero N] {y z : F c.S.tape.Cut}
    (p : Arch.Prepared c.S.tape c.S.raw J w c.l N y z)
    (T : c.Tensor) (low : c.critical.mass ≤ scale c.q * u.L ^ 4)
    (ends : ∀ Y, c.S.Exposes c.slot (clip y (-C0) C0) Y → c.AtEnds w J Y)
    (path : ∀ X, c.S.Exposes c.slot p.padOffset X → c.AtPaths w J X) :
    ∃ Y Z, c.Primer w J N Y Z := by
  obtain ⟨Y,h⟩ := FS.exists_exposes c.slot (fun r => (p.recipe_Y r).fine.good)
  obtain ⟨I,dI,g⟩ := p.recipe_padded
  obtain ⟨Z,k⟩ := FS.exists_exposes c.slot (fun r => (g r).fine.good)
  refine ⟨Y,Z, pulse p.toSeed h T, correlation p.toSeed h, ends _ (h.clip ..), ?_,
    k.simple p.simple_padded, k.cap (by money) p.cap_padded, ?_, ?_, ⟨I,dI,?_⟩, ?_,
    path _ (k.cadd (c.exposes_offset w N))⟩
  · rw [k.dist_sq_eq (h.clip ..)]
    exact (c.slot_sum_le (fun _ => pow_le_pow_left₀ dist_nonneg p.close_padded 2)).trans
      (by money)
  · intro r
    rw [k.shows]
    exact .view (g r).fine
  · intro r
    rw [k.shows]
    intro _ a b e
    exact c.S.tie.stable_view_bop _ (k.good 1 r) a fun σ =>
      p.fresh_padded _ (a σ) (b σ) (e σ)
  · intro r
    rw [k.shows]
    exact uncolored_recipe T dI (g r)
  · exact (tally_balance k p.simple_padded p.cap_padded (fun r => (g r).fine)).trans
      (by money only [low, p.height_padded (c.S.calibrated T.tensor)])

end Activation.Scene
end OAI.NumberTheory.ShaFiniteness
