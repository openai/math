module

public import OAI.NumberTheory.RankCircuits.Aero.Sector
public import OAI.NumberTheory.RankCircuits.Bose.Basic

/-! # Two-ended instrument -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K A α : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
  (p : Price W v)

open Polynomial Chip
variable (lo hi : Pair S)

/-- Sensor device with plus at lower pair; requested powers at plus,
readout at minus. Convention output legs are indexed in that order. -/
abbrev scopeDev [CommRing A] (z : A) : Device S A :=
  (tap lo.site lo.score (C z + Polynomial.X)).row hi

/-- Unnormalized asset. -/
def scope [CommRing A] [Algebra K A] (z : A) :=
  mint (sectorMarket p) (scopeDev lo hi z)

def pulse := hingeCost (p.d lo.site hi.site) (hi.score - lo.score)

/-- Valid pair. -/
def Low := lo.score < hi.score ∨ lo = hi

lemma scope_val [CommRing A] (z : A) (j k : ℕ) :
    (scopeDev lo hi z).val (j,k) = j.choose k * z ^ (j-k) := by
  change ((C z + Polynomial.X)^j).coeff k = _
  rw [add_comm, coeff_X_add_C_pow,mul_comm]

variable [CommRing A] [Algebra K A]

lemma scope_mask (z : A) :
    scope p lo hi z =
      mint (sectorMarket p) (mask hi ∅ {lo} z) :=
  same ((bundle_singleton ..).symm.trans ((one_prod ..).symm.trans
    ((bundle_empty ..).symm.prod (Same.refl _))) |>.row _)

lemma issue_scope {B : Type} [CommRing B] [Algebra K B] (g : A →ₐ[K] B) (z : A) :
    issue g (scope p lo hi z) = scope p lo hi (g z) := by
  rw [scope,issue_mint]
  refine mint_eq (.refl _) (fun _ _ _ h => h) ?_ (fun _ => rfl)
  rintro ⟨j,k⟩
  change g ((scopeDev _ _ z).val (j,k)) = (scopeDev _ _ (g z)).val (j,k)
  rw [scope_val,scope_val,map_mul,map_natCast,map_pow]


variable {lo hi}

lemma via_scalar {D : Device S A} {c : ℝ} (h : Scalar p D c) :
    mint (sectorMarket p) D = coin c := by
  apply asset_ext
  intro R
  rw [← zero_add (coin c),run_coin,← mint_zero,run_mint,run_mint]
  exact h.bill R

lemma model_coin (F : Finset (Pair S)) {c : ℝ} (h : model p hi F = c) :
    mint (sectorMarket p) (modelDevice A hi F) = coin c :=
  via_scalar _ (h ▸ model_scalar ..)

lemma model_pulse (h : Low lo hi) :
    model p hi (∅ ∪ {lo}) = pulse p lo hi := by
  rw [Finset.empty_union]; exact model_wire _ _ _ h

lemma scope_zero (h : Low lo hi) :
    scope p lo hi (0:A) = coin (pulse p lo hi) := by
  rw [scope_mask,same (mask_zero ..)]
  exact model_coin _ _ (model_pulse _ h)

lemma pulse_le_scope (h : Low lo hi) (z : A) :
    coin (pulse p lo hi) ≤ scope p lo hi z := by
  rw [scope_mask, ← model_coin _ _ (model_pulse _ h)]
  exact via (mask_high ..)

lemma scope_supply (h : Low lo hi) (x y : A) :
    scope p lo hi (x+y) ≤ port p hi x + port p lo y + coin (pulse p lo hi) := by
  rw [scope_mask,← bank_singleton,← bank_singleton _ lo,
    ← Finset.insert_empty (a := hi),bank,bank,← mint_prod]
  exact via_fee fun R => model_pulse p h ▸ mask_bill_free ..


lemma scope_pay (h : Low lo hi) (z : A) :
    scope p lo hi z ≤ port p lo z + coin (pulse p lo hi) := by
  rw [add_comm, ← scope_zero (A:=A) _ h, scope_mask, scope_mask,
    ← bank_singleton, bank, ← mint_prod]
  nth_rw 1 [← zero_add z]
  exact via (mask_add_right ..)

lemma scope_via_stamp [Finite α] (h : Low lo hi) (hl : lo.score ≤ 0)
    {z : α → K} (hb : ∀ a, v (z a) ≤ 1) :
    scope p lo hi z ≤ stamp (sectorMarket p) lo.site z + coin (pulse p lo hi) :=
  (scope_pay _ h _).trans (add_le_add (stamp_port fun a _ =>
    add_nonpos hl (Real.log_nonpos (v.nonneg _) (hb a))) le_rfl)
