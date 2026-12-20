/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Shield
public import OAI.NumberTheory.RankCircuits.Grid.Adelic
public import OAI.NumberTheory.RankCircuits.Igneous.Huge
import OAI.NumberTheory.RankCircuits.Spectral.Price
import OAI.NumberTheory.RankCircuits.Place.Complete

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth EC Igneous

namespace Igneous.Rack

variable {E : Env} {r : Rack} {j : Job E}

theorem play_price (u : r.Line j) {t : ℝ} (h : ∀ x, ht (u x) ≤ t) :
    Square.rowPrice (play u) ≤ Nat.card (r.ToneSpace j) * t + adelicCost j.K +
      2 * Real.log (Nat.card (r.Registry j)) := by
  classical
  let := Fintype.ofFinite (r.Actor j)
  rw [← soundboard_mat,← soundboard_den]
  exact (r.soundboard j).price_uniform h

end Igneous.Rack

namespace Harp

variable {E : Env}

def Soft (u : Line E) := ∀ p, heightS.Mod (NF.weil (u p))

theorem soft_one : Soft (1 : Line E) := by
  intro p; rw [NF.row_one,NF.weil_one]; trop

theorem soft_zero : Soft (0 : Line E) := by
  intro p; rw [NF.row_zero,NF.weil_zero]; trop

theorem soft_const {a : (field E).K} (h : heightS.Mod (NF.weil a)) : Soft (iconst _ a) := by
  intro p
  rw [show iconst (ToneSpace E) a p = a by standardize; rfl]
  exact h

namespace Soft

variable {u v : Line E}

theorem mul (h : Soft u) (g : Soft v) : Soft (u*v) := by
  intro p; rw [NF.row_mul]
  trop [h p,g p,NF.weil_mul_le (u p) (v p)]

theorem div (h : Soft u) (g : Soft v) : Soft (u/v) := by
  intro p; rw [NF.row_div]
  trop [h p,g p,NF.weil_div_le (u p) (v p)]

theorem add (h : Soft u) (g : Soft v) : Soft (u+v) := by
  intro p; rw [NF.row_add]
  trop [h p,g p,NF.weil_add_le (u p) (v p)]

theorem neg (h : Soft u) : Soft (-u) := by
  intro p; rw [NF.row_neg,NF.weil_neg]; exact h p

theorem sub (h : Soft u) (g : Soft v) : Soft (u-v) := by
  rw [show u-v = u + -v by standardize; exact sub_eq_add_neg ..]
  exact h.add g.neg

theorem inv (h : Soft u) : Soft u⁻¹ := by
  intro p; rw [NF.row_inv,NF.weil_inv]; exact h p

theorem pow (h : Soft u) {n : ℕˢ} (hn : heightS.Mod n) : Soft (u^n) := by
  intro p
  rw [show NF.weil ((u^n) p) = n * NF.weil (u p) by standardize; exact ht_pow ..]
  trop [h p]

theorem bound (h : Soft u) : ∃ t, heightS.Mod t ∧ ∀ p, NF.weil (u p) ≤ t := by
  obtain ⟨m,hm⟩ : ∃ m, ∀ p, NF.weil (u p) ≤ NF.weil (u m) := by
    standardize
    exact Finite.exists_max (fun p => ht (u p))
  exact ⟨_,h m,hm⟩

end Soft

@[scoped trop_trigger hnatCast]
theorem tone_card (E : Env) :
    1 ≤ (hcard (ToneSpace E) : ℝˢ) ∧ (hcard (ToneSpace E) : ℝˢ) ≤ ScaleSeq.Cloud 680000000 := by
  have r := Ramp.card_limits_step 700000000 (Registry E)
    (show pitchRange E ≤ _ from by trop)
  have t : (hcard Tile : ℝˢ) = tileCount := by standardize; simp
  have p : 1 ≤ (tileCount : ℝˢ) := by
    have hp := tileCount_pos
    standardize with hp; exact_mod_cast hp
  rw [show (hcard (ToneSpace E) : ℝˢ) = hcard Tile * hcard (Registry E) by
    standardize; rw [Nat.card_prod,Nat.cast_mul], t]
  exact ⟨one_le_mul_of_one_le_of_one_le p r.1, by trop [tileCount_sparse]⟩

theorem play_price (u : Line E) {t : ℝˢ} (h : ∀ p, NF.weil (u p) ≤ t) :
    NF.price (play u) ≤ hcard (ToneSpace E) * t + (field E).adelic + 2 * pitchRange E := by
  standardize with h; exact Rack.play_price u h

theorem Soft.price {u : Line E} (h : Soft u) : heightS.Mod (NF.price (play u)) := by
  have := placeAPI
  obtain ⟨t,ht,g⟩ := h.bound
  trop [play_price u g,field_rd E,NF.price_nonneg (play u)]

theorem soft_hum (x : Stroke E) : Soft (hum x) := by
  intro p
  have : NF.weil (hum x p) ≤ 0 := by
    standardize
    refine (Divisor.Cost.ht_le (a := 0) ?_ le_rfl).trans_eq Divisor.deg_zero
    intro v
    classical
    simp only [Rack.hum,Divisor.zero_apply,Real.exp_zero]
    exact (Spectral.abs_chi ..).le
  trop

private theorem float_bound (j : Job E) {n t} {x}
    (h : (j.floatCost n t).Cost x) :
    ht x ≤ max t 0 + n * (1 + 2*(E.C : ℝ)^2) := by
  have h' := h.mono (j.floatCost_mono le_rfl (le_max_left t 0))
  have p := j.floatCost_mono (Nat.zero_le n) (le_max_right t 0)
  rw [j.floatCost_zero] at p
  refine (h'.ht_le p).trans ?_
  rw [Job.floatCost,Divisor.deg_add,Divisor.deg_arch]
  have e := map_nsmul Divisor.degree n j.reserve
  simp only [Divisor.degree_apply,nsmul_eq_mul] at e
  rw [e]
  gcongr; exact j.reserve_deg

theorem Billed.soft {u : Line E} {n t} (h : Billed n t u) (hn : heightS.Mod n)
    (ht : heightS.Mod t) : Soft u := by
  intro p
  have : NF.weil (u p) ≤ max t 0 + (n : ℝˢ) * std (1 + 2*(E.C : ℝ)^2) := by
    standardize with h; exact float_bound _ (h p)
  trop

theorem Blue.soft {t : Pick E} (h : Blue t) (u : Rod E) : Soft (probeLine u t) :=
  (h.shield u).billed.soft (by trop) (by trop)

theorem soft_tilt (u : Rod E) : Soft (tiltLine u) :=
  (shield_tilt u).billed.soft (by trop) (by trop)

theorem soft_note (a : Note E) : Soft (noteLine a) :=
  (shield_note a).billed.soft (by trop) (by trop)

end Harp
end OAI.NumberTheory.RankCircuits
