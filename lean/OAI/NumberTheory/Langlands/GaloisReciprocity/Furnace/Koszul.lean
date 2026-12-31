module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.ReadPrice
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Mechanics.Copies
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Tan

/-!
# Cost bound for the negative envelope

P8 A4c. Apply copies lemma to the envelope at thresholds of
differentiability of cost and rank. Choose derivative as price
per extra width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open OrderDual ArithmeticIntersections _root_.MeasureTheory Set

variable {K : Sky} {S : Static} {R : Arith} {k : Seat R K} {b : MountOp S R}
variable {F : Surface K S} {D : Deck k b F} {A : Alphabet}
variable {L X : Shape K}

variable {x : (F.slot L).Cut A} {ε : ℝ}

/-- Constant-slope bound at one threshold. -/
structure SlopeAt (N : D.Negative x) (ε t σ : ℝ) : Prop where
  mem : t ∈ Ioo (0 : ℝ) 1
  nonneg : 0 ≤ σ
  bound ⦃w : ℝ⦄ (hw : t * L.mass ≤ w) :
    k.ht (b.r.tile A) w (N.j t w) ≤ ↑(ε + (w - t * L.mass) * σ : ℝ)

namespace FurnaceData

open Filter Topology

private theorem small (h : FurnaceData D)
    (hL : L.Active) (he : F.fuel x ≤ ε) (N : D.Negative x)
    {v : ℝ} (hv : 0 < v) (hv' : v ≤ L.mass) :
    k.ht (b.r.tile A) v (N.stamp v) ≤ ε := by
  have lim : Tendsto (fun w : ℝ => ε + (w - L.mass) * L.otherMass)
      (𝓝[>] L.mass) (𝓝 ε) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have := (tendsto_const_nhds (x := ε)).add
      (((tendsto_id (α := ℝ) (x := 𝓝 L.mass)).sub_const L.mass).mul_const L.otherMass)
    simpa using this
  apply ge_of_tendsto (EReal.tendsto_coe.mpr lim)
  filter_upwards [self_mem_nhdsWithin] with w hw
  change L.mass < w at hw
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [← N.stamp_rad p hv (hv'.trans hw.le)]
  refine ((h.mech A).ht_rad_le p hv (hv'.trans hw.le) _).trans ?_
  rw [N.wide hw]
  refine (h.ht_le _ hL.reg hw x).trans ?_
  change (F.fee L).bill x + ↑(w * L.otherMass : ℝ) ≤ _
  rw [show w * L.otherMass = L.mass * L.otherMass + (w - L.mass) * L.otherMass by ring,
    EReal.coe_add, ← add_assoc, EReal.coe_add]
  exact add_le_add he le_rfl

private theorem cost (h : FurnaceData D) (hL : L.Active)
    (he : F.fuel x ≤ ε) (N : D.Negative x) :
    ∃ H : ℝ → ℝ, MonotoneOn H (Icc 0 L.mass) ∧ 0 ≤ H 0 ∧ H L.mass ≤ ε ∧
      ∀ w : ℝ, 0 < w → w ≤ L.mass → k.ht (b.r.tile A) w (N.stamp w) = H w := by
  let M := h.mech A
  let H (w : ℝ) := if 0 < w then (k.ht (b.r.tile A) w (N.stamp w)).toReal else 0
  have h0 : H 0 = 0 := by simp [H]
  have hH (w : ℝ) (hw : 0 < w) (hw' : w ≤ L.mass) :
      k.ht (b.r.tile A) w (N.stamp w) = H w := by
    have hlo := M.ht_nonneg hw (N.stamp w)
    have hhi := h.small hL he N hw hw'
    dsimp [H]
    rw [ite_eq_left hw, EReal.coe_toReal
      (hhi.trans_lt (EReal.coe_lt_top _)).ne ((show (⊥ : EReal) < 0 by simp).trans_le hlo).ne']
  refine ⟨H, ?_, h0.ge, ?_, hH⟩
  · intro v hv w hw hvw
    rcases hvw.eq_or_lt with rfl | hvw
    · exact le_rfl
    rw [← EReal.coe_le_coe_iff, ← hH w (hv.1.trans_lt hvw) hw.2]
    rcases hv.1.eq_or_lt with rfl | hv'
    · rw [h0, EReal.coe_zero]
      exact M.ht_nonneg hvw _
    · rw [← hH v hv' hv.2, ← N.stamp_rad ⟨2, Nat.prime_two⟩ hv' hvw.le]
      exact M.ht_rad_le _ hv' hvw.le _
  · rw [← EReal.coe_le_coe_iff, ← hH _ hL.pos le_rfl]
    exact h.small hL he N hL.pos le_rfl

theorem koszul [R.Coherent] (h : FurnaceData D) (hL : L.Active)
    (he : F.fuel x ≤ ε) (N : D.Negative x) :
    ∃ σ : ℝ → ℝ, IntegrableOn σ (Ioo 0 1) ∧
      (∫ t in Ioo (0 : ℝ) 1, σ t) ≤ ε / L.mass ∧
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), SlopeAt N ε t (σ t) := by
  obtain ⟨H, hm, hn, he, hH⟩ := h.cost hL he N
  obtain ⟨σ, hi, hle, hae⟩ := cost_derivative hL.pos hm hn he
  refine ⟨σ, hi, hle, ?_⟩
  have hr := tangent_slope (k := fun t => rk ((F.resp x).ge t))
    (f := fun w => rk (N.stamp w)) hL.pos (fun t => rk_nonneg ((F.resp x).ge t))
    (fun _t ht _w hw => N.stamp_bound ht hw)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae, hr] with t ht hd hr
  refine ⟨ht, hd.1, ?_⟩
  intro w hw
  have hv := mul_pos ht.1 hL.pos
  have hv' := mul_le_of_le_one_left hL.pos.le ht.2.le
  refine ((h.mech A).tangent hv N.stamp (N.j t)
    (fun r _ hs hs' => N.stamp_rad r hs hs'.le)
    (N.eq_stamp ht) (fun r _ _ => N.j_rad r ht) H
    (fun s hs hs' => hH s hs (hs'.trans hv')) hr hd.2 hw ?_).trans ?_
  · rw [← N.eq_stamp ht, N.rk_j ht hw, N.rk_j ht le_rfl]; ring
  · exact EReal.coe_le_coe_iff.mpr (add_le_add
      ((hm ⟨hv.le, hv'⟩ ⟨hL.pos.le, le_rfl⟩ hv').trans he) le_rfl)

end FurnaceData
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
