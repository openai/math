/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module

public import OAI.NumberTheory.RankCircuits.Freeze.Boarding
public import OAI.NumberTheory.RankCircuits.Archive.Palette

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Harp Square

set_option synthInstance.maxSize 4096

variable {E : Env} {z : Archive}

namespace Course
variable (C : Course z)

/-- Reference horizontal coarsening and rate. -/
@[internal, trop_unfold] def base : ℕˢ := levelC z.E C.level hor
@[internal, trop_unfold] def eta : ℝˢ := levelPrice z.E C.level hor

theorem cost_eq (c : ℕˢ) :
    C.cost c = rank z.E * labelCost z.E C.level c * (1+1/S) := by
  rw [cost,ticket_eq]
  rw [show ((1 : ℤˢ) : ℝˢ) = 1 by standardize; norm_cast,one_pow,one_mul]

theorem cost_base :
    C.cost C.base = rank z.E * (anchorFreq / C.eta) * (1+1/S) := by
  rw [cost_eq,base,labelCost_hor]; rfl

theorem admits_base : C.Admits C.base := by
  refine ⟨levelC_dvd .., ?_⟩
  trop [C.cost_base]

@[internal] def scaled (u : ℝˢ) :=
  encode z.E (baseDensity z.E C.level hor) (C.eta * anchorFreq / u)

theorem scaled_spec {u} (hu : LowFreq u) :
    0 < (C.scaled u : ℝˢ) ∧
    baseDensity z.E C.level hor * (C.scaled u : ℝˢ)^2 ≤ C.eta * anchorFreq / u ∧
    C.eta * anchorFreq / u < baseDensity z.E C.level hor *
      (C.scaled u : ℝˢ)^2 * primeBase z.E^2 := by
  refine ⟨?_, encode_spec _ (by trop) (by trop)⟩
  have h : 0 < C.scaled u := encode_pos ..
  standardize with h; positivity

theorem scaled_cheap {u} (hu : LowFreq u) :
    C.cost (C.scaled u) ≤ wickRatio^5 := by
  rw [cost_eq,labelCost]
  trop [C.scaled_spec hu, base_hv z.E C.level]

theorem admits_scaled {u} (hu : LowFreq u) : C.Admits (C.scaled u) :=
  ⟨encode_dvd ..,(C.scaled_cheap hu).trans (by trop)⟩

end Course

@[trop_unfold] def SmallStep (s : Slot) (j : ℤˢ) :=
  (j:ℝˢ) ≼ shearBase * hsqrt s.a

namespace Torch
variable (T : Torch z)

/-- Remote return operator. -/
@[internal] def returner (j : ℤˢ) := T.branch (T.rock (iconst _ j))

variable {s : Slot} {j : ℤˢ}

theorem stub_small_step (hs : Low s) (hj : SmallStep s j) :
    T.stub j ≤ wickRatio^5 := by
  rw [stub_formula]
  trop

theorem small_signal (hs : Low s) (hj : SmallStep s j) :
    Signal (wickRatio^5) (T.rock (iconst _ j)) :=
  T.rock_signal fun _ => by rw [iconst_apply]; exact T.stub_small_step hs hj

theorem returner_clearance (hs : Low s) (hj : SmallStep s j) :
    Clearance (T.returner j) :=
  ((T.small_signal hs hj).safe (by trop)).clearance _

end Torch

variable [PlaceAPI]


theorem ash_small (z : Archive) : (QS 200).Mod z.main.ash := by
  let B := 2 * (z.main.k.rd + std (z.E.C : ℝ))
  let bad : HFinset (fixed Nat.Primes) := ★(z.E.bad)
  have off (p) (h : p ∉ bad) : z.main.coal p = 0 := by
    have e : z.main.k.diff p = 0 := z.main.k.diff_zero fun hp =>
      h (by have g := z.staff.ram p hp; unfold bad;standardize with g;exact g)
    standardize with e; simp [e]
  have on (p : HPrime) (h : p ∈ bad) : z.main.coal p ≤ B := by
    have l : p.log ≤ std (z.E.C : ℝ) := by
      unfold bad at h
      standardize with h
      exact (Real.log_le_self (by exact_mod_cast p.prop.pos.le : 0 ≤ (p.val : ℝ))).trans (by exact_mod_cast z.E.bad_le p h)
    exact (z.main.coal_bounds p).2.trans
      (mul_le_mul_of_nonneg_left (add_le_add (z.main.diff_le p) l) (by norm_num))
  have bp : 0 ≤ B := by unfold B;trop [show 0 ≤ std (z.E.C : ℝ) by standardize; positivity]
  have h : hsumOn z.main.primes z.main.coal ≤ (HFinset.card bad : ℝˢ)* B := by
    standardize with off on bp
    rw [FMeasure.eval_count]
    have aux {f : Nat.Primes → ℝ} {S : Finset Nat.Primes} {b : ℝ}
        (off : ∀ p, p ∉ S → f p = 0) (on : ∀ p, p ∈ S → f p ≤ b) (h : 0 ≤ b)
        (T : Finset Nat.Primes) : T.sum f ≤ S.card * b := by
      rw [← Finset.sum_subset (show T ∩ S ⊆ T from Finset.inter_subset_left)
        (fun p m nm => off p (fun l => nm (Finset.mem_inter.mpr ⟨m,l⟩)))]
      exact (Finset.sum_le_card_nsmul _ _ _ (fun p m => on p (Finset.mem_inter.mp m).2)).trans
        (by rw [nsmul_eq_mul]; gcongr; exact Finset.inter_subset_right)
    exact aux off on bp _
  have sz : (HFinset.card bad : ℝˢ) = std (z.E.bad.card : ℝ) := by
    unfold bad;standardize;rfl
  have v := z.main.ash_bounds.1
  have r : (QS 200).Mod z.main.k.rd := field_rd _
  rw [sz] at h;unfold B at h
  unfold Station.ash at *
  trop only [h,v,r]

theorem frost_low (z : Archive) {s : Slot} (l : Low s) :
    z.main.frostFee s ≤ wickRatio * s.nu / Q 2000000 := by
  have := ash_small z
  trop

theorem frost_high (z : Archive) :
    z.main.frostFee hiSlot ≤ hiSlot.mu / Q 2000000 := by
  have := ash_small z
  trop

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
