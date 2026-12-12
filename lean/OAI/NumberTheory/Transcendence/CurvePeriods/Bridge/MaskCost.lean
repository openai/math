module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Bounds
public import OAI.NumberTheory.Transcendence.CurvePeriods.Core.Growth

/-!
# Growth costs for exchange

The buffer price has linear exponent `lam^20 * N` in gate
amplification; as a mere dimension the buffer is cheap. The clock
dimensions and costs of fixed affine gauges are also cheap.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Clock Asymptotics Filter
open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

/-! ## Buffer -/

variable {L : ℕ}

theorem M_le (p : Pace L) : (M p : ℝ) ≤ lam L ^ 20 * p.N :=
  Nat.floor_le (mul_nonneg (pow_nonneg (lam_pos L).le _) (Nat.cast_nonneg _))

theorem M_le_N (p : Pace L) : M p ≤ p.N :=
  Nat.cast_le (α := ℝ) |>.mp ((M_le p).trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (pow_le_one₀ (lam_pos L).le (lam_le_one L))))

theorem sublight_M (L : ℕ) : Sublight (fun p : Pace L ↦ (M p : ℝ)) :=
  (N_sublight L).nat_mono M_le_N

theorem M_eq (L : ℕ) : ∀ᶠ p in fast L, (M p : ℝ) = lam L ^ 20 * p.N := by
  let d := ((2 : ℕ) ^ (L ^ 2)) ^ 20
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [eventually_dvd L hd] with p hp
  have dvd : d ∣ p.N := by rw [← p.N_eq 0]; exact dvd_mul_of_dvd_right (hp 0) _
  have he : ((p.N / d : ℕ) : ℝ) = lam L ^ 20 * p.N := by
    rw [Nat.cast_div_charZero dvd, lam, inv_pow, div_eq_inv_mul]
    simp [d]
  rw [M, ← he, Nat.floor_natCast]

theorem tendsto_M (L : ℕ) : Tendsto M (fast L) atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp (tendsto_N L)).const_mul_atTop (pow_pos (lam_pos L) 20))

namespace Tiles

theorem sublight_head (t : Tiles) (L : ℕ) :
    Sublight (fun p : Pace L ↦ (Fintype.card (t.Head p) : ℝ)) := by
  simp only [Head, Buffer, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact (Sublight.const _).mul (sublight_M L)

theorem sublight_slot (t : Tiles) (L : ℕ) :
    Sublight (fun p : Pace L ↦ (Fintype.card (t.Slot p) : ℝ)) := by
  exact ((t.sublight_head L).mul (Sublight.const (Fintype.card t.Track))).congr fun p ↦ by
    simp [Slot]

end Tiles

/-! ## Clock sizes -/

variable {Y : Type}

/-- A family of masks with suitably small degree growth. -/
def LightMask (k : Pace L → StageClock L Y) : Prop :=
  (fun p ↦ ((k p).order : ℝ)) =o[fast L] light

namespace LightMask

variable {k : Pace L → StageClock L Y}

theorem of_total (h : ∀ i, (fun p ↦ ((k p).total i : ℝ)) =o[fast L] light) :
    LightMask k := by
  unfold LightMask
  simp only [order, Nat.cast_sum]
  convert IsLittleO.sum (s := Finset.univ)
    (A := fun i p ↦ ((k p).total i : ℝ)) (fun i _ ↦ h i) using 1
  funext p
  simp only [Finset.sum_apply]

theorem bound (h : LightMask k) (d : ℕ) :
    ∀ᶠ p in fast L, (k p).order * d ≤ p.N := by
  filter_upwards [little_light_bound (IsLittleO.const_mul_left h (d : ℝ)) zero_lt_one] with p hp
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, mul_comm]
  rw [one_mul] at hp
  exact hp.trans p.light_le

theorem card [Fintype Y] (h : LightMask k) :
    Sublight (fun p ↦ (Fintype.card (k p).Idx : ℝ)) := by
  have hs : Sublight (fun p ↦ ((k p).order : ℝ)) :=
    (Sublight.exp h).mono (fun _ ↦ Nat.cast_nonneg _) fun _ ↦
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine Sublight.nat_mono ?_ (fun p ↦ Idx.card_le _)
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact (hs.add (Sublight.const 1)).pow _

end LightMask

theorem light_aMask (L : ℕ) (Y : Type) : LightMask (fun p : Pace L ↦ aMask p Y) := by
  apply LightMask.of_total
  intro i
  simpa only [aMask, Nat.cast_add, Nat.cast_mul] using
    (slowLen_little_light i).add ((D_little_light i).const_mul_left (m L : ℝ))

theorem light_cMask (L : ℕ) (Y : Type) : LightMask (fun p : Pace L ↦ cMask p Y) := by
  apply LightMask.of_total
  intro i
  simpa only [cMask, Nat.cast_add, Nat.cast_mul] using
    (slowLen_little_light i).add ((D_little_light i).const_mul_left ((3 * m L : ℕ) : ℝ))

variable [Fintype Y]

theorem Tiles.sublight_gateIdx (t : Tiles) (L : ℕ) (Y : Type) [Fintype Y] :
    Sublight (fun p : Pace L ↦ (Fintype.card (t.GateIdx p Y) : ℝ)) :=
  ((light_aMask L Y).card.mul (t.sublight_slot L)).congr fun p ↦ by simp [Tiles.GateIdx]

/-! ## Fixed affine substitution costs -/

namespace LightMask

variable {k : Pace L → StageClock L Y} {S : Type*}
local notation "𝔸" => Alphabet (Samples L) (Cells L) Y

section
variable [SeminormedCommRing S] [NormOneClass S]

theorem aff (h : LightMask k) (M : Matrix 𝔸 𝔸 S) (v : 𝔸 → S) :
    Sublight (fun p ↦ ‖(k p).aff M v‖) :=
  (h.card.mul (Sublight.const_pow h (max 1 (‖M‖ + ‖v‖)))).mono (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_aff_le_of_sum _ (le_max_left ..) fun x ↦
      (add_le_add (M.row_le_opNorm x) (norm_le_pi_norm v x)).trans (le_max_right ..))

theorem shift (h : LightMask k) (v : 𝔸 → S) :
    Sublight (fun p ↦ ‖(k p).shift v‖) := by
  classical
  simp only [shift_eq]
  exact h.aff 1 v

theorem yLift (h : LightMask k) (M : Samples L → Matrix Y Y S) :
    Sublight (fun p ↦ ‖(k p).yLift M‖) :=
  h.aff _ _

end

theorem degree_aff (h : LightMask k) (M : Matrix 𝔸 𝔸 (Poly L)) (v : 𝔸 → Poly L) :
    ∀ᶠ p in fast L, ∀ i j, ((k p).aff M v i j).totalDegree ≤ p.N := by
  obtain ⟨d, hd⟩ := Finite.exists_le fun i : 𝔸 × 𝔸 ↦ (M i.1 i.2).totalDegree
  obtain ⟨e, he⟩ := Finite.exists_le fun i ↦ (v i).totalDegree
  filter_upwards [h.bound (max d e)] with p hp i j
  exact (degree_aff_le _ (fun x y ↦ le_max_of_le_left (hd (x, y)))
    (fun x ↦ le_max_of_le_right (he x)) i j).trans hp

theorem degree_shift (h : LightMask k) (v : 𝔸 → Poly L) :
    ∀ᶠ p in fast L, ∀ i j, ((k p).shift v i j).totalDegree ≤ p.N := by
  classical
  simp only [shift_eq]
  exact h.degree_aff 1 v

theorem gaugeBound [DecidableEq Y] {M N : Matrix 𝔸 𝔸 (Poly L)} {v w : 𝔸 → Poly L}
    (h : LightMask k) (hM : Upper M) (hN : Upper N) (hMN : M * N = 1) (hv : M *ᵥ w + v = 0) :
    ∀ᶠ p in fast L, GaugeBound p (k p) (Gauge.ofAffine hM hN hMN hv) := by
  filter_upwards [(h.aff M v).bound_one, (h.aff N w).bound_one,
    h.degree_aff M v, h.degree_aff N w] with p h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

end LightMask

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
