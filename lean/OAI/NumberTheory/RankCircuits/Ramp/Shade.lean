module
-- OAI.NumberTheory.EllipticRank: screen interface; remove old melt estimate.
public import OAI.NumberTheory.RankCircuits.Ramp.Screen

/-!
Marker masks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
set_option synthInstance.maxSize 4096

@[internal] def bitTime : Bit ⟶ᵢ ℝˢ :=
  opack fun j => tau (bitSlot j)

open Classical in
@[internal] def dark (hide : IPred Bit) : Bit ⟶ᵢ ℝˢ :=
  opack fun j => if j ∈ hide then -1 else bitTime j

theorem bitTime_apply (j) : bitTime j = tau (bitSlot j) := by standardize; rfl

open Classical in
theorem dark_apply (hide : IPred Bit) (j) :
    dark hide j = if j ∈ hide then -1 else bitTime j := by standardize; rfl

variable (E : EC.Env)

@[internal] def beads : Packet E ⟶ᵢ Bits E := opack Igneous.bits

theorem beads_apply (p) : beads E p = Igneous.bits p := by standardize; rfl

theorem disclosed_reveals (n : ℕˢ) :
    hSame (disclosed 1 n) (face (beads E) (screen bitTime n)) := by
  refine same_screen (fun p q => ?_)
  simp only [disclosed_apply,bitTime_apply,beads_apply]
  constructor
  · intro h j e
    have m := congrArg (fun z : Bits E => z j) h
    simpa [glow_val,e] using m
  · intro w; apply arr_ext; intro j; rw [glow_val,glow_val]
    split
    next g => simpa using w j g
    next => rfl

open Classical in
theorem gaps (hide : IPred Bit) (n : ℕˢ) (p : Packet E) (j : Bit) :
    withheld 1 hide n p j = if j ∈ hide then 0 else disclosed 1 n p j := by standardize; rfl

theorem withheld_reveals (hide : IPred Bit) (n : ℕˢ) :
    hSame (withheld 1 hide n) (face (beads E) (screen (dark hide) n)) := by
  refine same_screen (fun p q => ?_)
  simp only [dark_apply,bitTime_apply,beads_apply]
  constructor
  · intro h j e
    split at e
    · trop [stamp_bounds n]
    next g =>
      have m := congrArg (fun z : Bits E => z j) h
      simpa [gaps,g,disclosed_apply,glow_val,e] using m
  · intro w; apply arr_ext; intro j; rw [gaps,gaps]
    split
    · rfl
    next g =>
      simp only [disclosed_apply,glow_val]
      split
      next e => simpa using w j (by simpa [g])
      next => rfl

theorem dark_cost (E : EC.Env) (hide : IPred Bit) (s : BitSlot)
    (h : ∀ j, j ∈ hide → bitSlot j = s) :
    screenCost (HZMod (radix E)) bitTime (dark hide) =
      temp (tau s)^2 * (hcard (ISub hide) * primeLog E) := by
  classical
  unfold screenCost
  rw [info_zmod,radix_mass,← primeLog]
  have e (j : Bit) :
      (temp (bitTime j) - temp (dark hide j))^2 * primeLog E =
        if j ∈ hide then temp (tau s)^2 * primeLog E else 0 := by
    rw [dark_apply]
    split
    next g => rw [temp_zero (x := -1) (by norm_num), sub_zero, bitTime_apply,h j g]
    next => ring
  rw [funext e]
  standardize
  rw [FMeasure.eval_count,← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [mul_left_comm]
  congr! 6

end OAI.NumberTheory.RankCircuits.Ramp
