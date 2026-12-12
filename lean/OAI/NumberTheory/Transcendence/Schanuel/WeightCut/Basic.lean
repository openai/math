module

public import OAI.NumberTheory.Transcendence.Schanuel.WeightCut.Shift
public import OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Disk
public import OAI.NumberTheory.Transcendence.Schanuel.Signs.Defs

/-!
# Weight cut from plates to finite-volume trays

Assembly interfaces `WeightCut.Contract` (cut API) and `Cylinder.VeroneseInterpolation` (Veronese interpolation,
downstream of weight cut).

An outer finite band (measured in bits) slides with integral weight. Results:

* For sufficiently large fixed radius, on any lineup interval already
  resolved at finite scale, the shifted trays preserve relative lengths.
* The full marker cuts to shifted marker steps; this determines the
  absolute length as well.
* While cutting, arrows descend along change-of-weights. More strongly,
  certain pull and push equalities descend.

See `Contract` below (assembly node; proofs in other files).
Used both in cube interpolation and finale constructions of our Schanuel
proof.

Notation:

* `M` digit scale.
* `R` radius, measured naturally (bit count times log 2 divided by log k).
* `w` (`v`): weights of source (target), unsigned convention.
* `dial` from `WeightCut.Shift`. Its turn renormalizes matrix entries for the cut.
* `wcut` is literally strip; for its standard properties, just use
  the strip versions.
-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.WeightCut

open Growth Register FullRegister MovingFlags Filter
open scoped Alphabet

variable {ι α : Type}

/-- Width of outer tray. -/
abbrev outer (M : DigitScale ι) (R : ℕ) (i : ι) : ℕ := band R (M.k i)

/-- Middle index. -/
abbrev mid (M : DigitScale ι) (R : ℕ) (i : ι) : ℕ := radius R (M.k i)

/-- Shifted tray offset. -/
def offset (M : DigitScale ι) (R : ℕ) (w : α → ℕ) (a : α) (i : ι) : ℕ :=
  start R (w a) (M.k i) (M.N i)

section
variable [StateSpace.Facts]

/-- Weight cut on trays (right adjoint on wires). -/
abbrev wcut (M : DigitScale ι) (R : ℕ) [Finite α] (w : α → ℕ) (x : FullRegister M α) :
    Register M.toScaledFamily (outer M R) α :=
  strip (offset M R w) _ x

/-- Exact gap on all such lineup intervals.
See DiscContraction (for strip) to deduce exactness on subintervals/Disc transport. -/
def Exact (M : DigitScale ι) (R : ℕ) (lo : FullRegister M Unit) : Prop :=
  ∀ (α : Type) [Finite α] (w : α → ℕ), (∀ a, w a ≤ R) →
    (wcut M R w (marker M α)).length -
      (wcut M R w (lineup (fun _ => lo))).length =
    (marker M α).length - (lineup (fun _ : α => lo)).length

end

section
variable (M : DigitScale ι) (R : ℕ)

lemma outer_le : ∀ᶠ i in M.U, outer M R i ≤ M.N i := by
  filter_upwards [M.K.grows.eventually (band_upper R), M.deep 1] with i hi hm
  rw [one_mul] at hm
  exact_mod_cast hi.trans hm

lemma offset_le {w : α → ℕ} (hw : ∀ a, w a ≤ R) :
    ∀ᶠ i in M.U, ∀ a, offset M R w a i ≤ M.N i :=
  (outer_le M R).mono fun _ hi a => start_le (hw a) hi

lemma fits {w : α → ℕ} (hw : ∀ a, w a ≤ R) :
    ∀ᶠ i in M.U, ∀ a, offset M R w a i + outer M R i ≤ M.width i :=
  (outer_le M R).mono fun _ hi a => end_le (hw a) hi

lemma eval_mid :
    M.eval (fun i => mid M R i * Real.log 2) = (R : RealGerm M.U) := by
  rw [← map_natCast (algebraMap ℝ (RealGerm M.U)), Scale.eval_tendsto_iff]
  refine ((radius_tendsto R).comp M.K.grows).congr fun i => ?_
  rw [M.weight_eq, ← div_eq_inv_mul]
  rfl

lemma mass_mid (α : Type) [Finite α] :
    M.mass (fun i => ComplexDigits (mid M R i) α) = Nat.card α * (2 * (R : RealGerm M.U)) := by
  have :
      M.mass (fun i => ComplexDigits (mid M R i) α) =
        algebraMap ℝ (RealGerm M.U) (Nat.card α * (2 * (R : ℝ))) := by
    rw [ScaledFamily.mass, Scale.eval_tendsto_iff]
    refine ((((radius_tendsto R).const_mul (2 : ℝ)).const_mul (Nat.card α : ℝ)).comp
      M.K.grows).congr fun i => ?_
    rw [M.weight_eq, ComplexDigits.width_eq]
    simp only [Function.comp_apply, mid, DigitScale.k, MovingFlags.LogScale.log]
    ring
  simpa [map_ofNat] using this

lemma mass_outer (α : Type) [Finite α] :
    M.mass (fun i => ComplexDigits (outer M R i) α) = Nat.card α * (4 * (R : RealGerm M.U)) := by
  have e : outer M R = mid M (R + R) := funext fun _ => (radius_add ..).symm
  rw [e, mass_mid, Nat.cast_add]
  ring

end

open Specialization

/-- Weight cut API. -/
class Contract : Prop where
  wcut_marker {ι : Type} [StateSpace.Facts] (M : DigitScale ι) (R : ℕ) (α : Type) [Finite α] :
    wcut M R 0 (marker M α) = step _ _ α (mid M R)
  length_wcut_marker {ι : Type} [StateSpace.Facts] (M : DigitScale ι) (R : ℕ)
      {α : Type} [Fintype α] {w : α → ℕ} (hw : ∀ i, w i ≤ R) :
    (wcut M R w (marker M α)).length = 2 * ∑ i, (R + (w i : RealGerm M.U))
  exact_eventually {ι : Type} [StateSpace.Facts] {M : DigitScale ι} {lo : FullRegister M Unit}
      (hl : LimitState.Band 0 1 lo) (hl' : lo ≤ marker M Unit)
      (hr : Signs.Resolved lo (marker M Unit)) :
    ∀ᶠ R in atTop, Exact M R lo
  /-- Arrows for integral entries downstairs which upstairs are
  subpower after turning by weight shifts. (Integral entries themselves
  needn't be subpower.) -/
  arrow_wcut {ι : Type} [StateSpace.Facts] {M : DigitScale ι} {R : ℕ}
      {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      {w : α → ℕ} {v : β → ℕ} (hw : ∀ i, w i ≤ R) (hv : ∀ i, v i ≤ R)
      {x : FullRegister M α} {y : FullRegister M β}
      (hx : LimitState.Band 0 1 x) (hy : LimitState.Band 0 1 y)
      (hx' : x ≤ marker M α) (hy' : y ≤ marker M β)
      {m : Matrix β α (UltraGerm M.U ℤ)}
      (hm : M.Small ((dial M.K).turn w v (m.map (glow M.U))))
      (h : Arrow ((dial M.K).turn w v (m.map (glow M.U))) x y) :
    Arrow (m.map (glow M.U)) (wcut M R w x) (wcut M R v y)

  /-- Pull commutes with cut for small integral entries. -/
  pull_wcut {ι : Type} [StateSpace.Facts] {M : DigitScale ι} {R : ℕ}
      {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      {w : α → ℕ} {v : β → ℕ} (hw : ∀ i, w i ≤ R) (hv : ∀ i, v i ≤ R)
      {m : Matrix β α (UltraGerm M.U ℤ)} (hm : M.Small m)
      {y : FullRegister M β} (hy : LimitState.Band 0 1 y) :
    pull (m.map (glow M.U)) (wcut M R v y) =
      wcut M R w (pull ((dial M.K).turn w v (m.map (glow M.U))) y)
  /-- Push commutes with cut for small integral quotients on the exact interval.
  The map should be split compatibly with weights, in both directions with
  small integral entries (up to scalar). -/
  push_wcut {ι : Type} [StateSpace.Facts] {M : DigitScale ι} {R : ℕ}
      {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      {w : α → ℕ} {v : β → ℕ} (hw : ∀ i, w i ≤ R) (hv : ∀ i, v i ≤ R)
      {m : Matrix β α (UltraGerm M.U ℤ)} (hm : M.Small m) (hwt : PreservesWeights w v m)
      (hsec : ∃ c : UltraGerm M.U ℤ, M.K.log.Sub c ∧ c ≠ 0 ∧
        ∃ n : Matrix α β (UltraGerm M.U ℤ), m * n = c • 1 ∧ M.Small n ∧ PreservesWeights v w n)
      {lo : FullRegister M Unit} (hl : LimitState.Band 0 1 lo) (hmx : Maxwell M lo)
      (he : Exact M R lo)
      {x : FullRegister M α} (hx : x ∈ Set.Icc (lineup (fun _ => lo)) (marker M α)) :
    push (m.map (glow M.U)) (wcut M R w x) =
      wcut M R v (push ((dial M.K).turn w v (m.map (glow M.U))) x)

export Contract (wcut_marker length_wcut_marker exact_eventually arrow_wcut pull_wcut push_wcut)

end OAI.NumberTheory.Transcendence.Schanuel.WeightCut

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder
open Register FullRegister
open scoped Alphabet

/-- Veronese interpolation from the cylinder rule and positive edges. -/
def VeroneseInterpolation : Prop :=
  ∀ [StateSpace.Facts] {ι : Type} {M : DigitScale ι} {d : ℕ} (x : Fin (d+1) → FullRegister M Unit),
    Sturdy M.toScaledFamily M.k →
    Antitone x →
    x 0 ≤ marker M Unit →
    (∀ i, Tight (x i)) →
    (∀ i, Maxwell M (x i)) →
    (∀ i : Fin d, Signs.Pos (x i.succ) (x i.castSucc)) →
    Signs.Resolved (x (Fin.last d)) (marker M Unit) →
    Interpolation.VeroneseDisk x

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder
