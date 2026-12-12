module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Quasilinearization

/-!
# Metric slope inequality for limit states
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

namespace LimitState

variable {ι : Type*} {B : ScaledFamily ι} {X : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)]
variable [∀ i, Alphabet (X i)]

theorem bracket_cut (a b : LimitState B X) (s : ℝ) :
    let c := b ⊓ shift a s
    bracket a c c b = algebraMap ℝ _ s * D b c := by
  dsimp only
  rw [bracket_comm, D_of_le inf_le_left, ← bracket_shift _ _ a s,
    ← bracket_add _ _ a (shift a s) (b ⊓ shift a s), bracket_inf, add_zero]

theorem bracket_cut' (a b : LimitState B X) (s : ℝ) :
    let c := a ⊔ shift b (-s)
    bracket a c c b = algebraMap ℝ _ s * D c a := by
  dsimp only
  rw [D_of_le le_sup_left, ← bracket_unshift _ _ b s,
    ← bracket_add _ _ (shift b (-s)) b (a ⊔ shift b (-s)), bracket_sup, zero_add]

theorem sq_cut (a b : LimitState B X) (s : ℝ) :
    let c := b ⊓ shift a s
    sq a b = sq a c + sq c b + 2 * algebraMap ℝ _ s * D b c := by
  dsimp only
  rw [mul_assoc, ← bracket_cut]
  exact bracket_square ..

theorem sq_cut' (a b : LimitState B X) (s : ℝ) :
    let c := a ⊔ shift b (-s)
    sq a b = sq a c + sq c b + 2 * algebraMap ℝ _ s * D c a := by
  dsimp only
  rw [mul_assoc, ← bracket_cut']
  exact bracket_square ..

variable {a b : LimitState B X} {s : ℝ}

/-- Upper and lower slope bounds, cutting from below. -/
theorem slope (h : a ≤ b) (hs : 0 ≤ s) :
    let c := b ⊓ shift a s
    2 * algebraMap ℝ _ s * D b c ≤ sq b a - sq b c ∧
    sq b a - sq b c ≤ 2 * algebraMap ℝ _ s * D b a := by
  let c := b ⊓ shift a s
  have h₁ : a ≤ c := le_inf h (le_shift _ hs)
  have h₂ : c ≤ b := inf_le_left
  rw [sq_comm b a, sq_cut a b s, sq_comm c b]
  constructor
  · linear_combination sq_ge_zero a c
  · have bound := sq_le_of_shift h₁ (show c ≤ shift a s from inf_le_right)
    have key := sq_ge_zero a c
    rw [D_of_le h₁] at bound
    rw [D_of_le h₂, D_of_le h]
    linear_combination 2 * bound + key

/-- Upper and lower slope bounds, cutting from above. -/
theorem slope' (h : a ≤ b) (hs : 0 ≤ s) :
    let c := a ⊔ shift b (-s)
    2 * algebraMap ℝ _ s * D c a ≤ sq a b - sq a c ∧
    sq a b - sq a c ≤ 2 * algebraMap ℝ _ s * D b a := by
  let c := a ⊔ shift b (-s)
  have h₁ : a ≤ c := le_sup_left
  have h₂ : c ≤ b := sup_le h (shift_le _ (neg_nonpos.mpr hs))
  rw [sq_cut' a b s]
  constructor
  · linear_combination sq_ge_zero c b
  · have bound := sq_le_of_shift h₂ (show b ≤ shift c s from le_shift_iff.mpr le_sup_right)
    have key := sq_ge_zero c b
    rw [D_of_le h₂] at bound
    rw [D_of_le h₁, D_of_le h]
    linear_combination 2 * bound + key

theorem D_shift_bound (a b : LimitState B X) (s : ℝ) :
    2 * algebraMap ℝ _ s * D (shift a (-s)) b ≤ sq a b := by
  rw [sq_comm, sq_cut' b a s, sup_comm, D_sup_left_of_le (le_refl b)]
  exact le_add_of_nonneg_left (add_nonneg (sq_ge_zero ..) (sq_ge_zero ..))

theorem D_shift_le (a b : LimitState B X) (_hs : 0 ≤ s) :
    2 * algebraMap ℝ _ s * D (shift a (-s)) b ≤ sq a b :=
  D_shift_bound a b s

theorem shift_le_of_sq_eq_zero (h : sq a b = 0) (hs : 0 < s) :
    shift a (-s) ≤ b := by
  have p : (0 : RealGerm B.U) < algebraMap ℝ _ s := by
    simpa using (algebraMap_strictMono (RealGerm B.U)) hs
  rw [le_def]
  by_contra k
  exact (D_shift_bound a b s).not_gt (by
    rw [h]; exact mul_pos (by positivity) (lt_of_le_of_ne (D_nonneg ..) (Ne.symm k)))

theorem D_gain (h : ¬ a ≤ b) :
    ∃ r > (0 : ℝ), algebraMap ℝ _ r ≤ D a b := by
  have k : 0 < D a b := lt_of_le_of_ne (D_nonneg ..) (fun e => h (le_def.mpr e.symm))
  obtain ⟨r, p, hr⟩ := trim_pos_iff.mp k
  refine ⟨r, p, ?_⟩
  rw [← trim_const]
  exact trim_mono hr

theorem D_young (a b : LimitState B X) (r : ℝ) :
    2 * algebraMap ℝ _ r * D a b ≤ algebraMap ℝ _ r ^ 2 * sq a b + B.mass X := by
  have h := bracket_young (a ⊓ b) a a (shift a 1) r
  rw [bracket_shift, map_one, one_mul, ← D_via_inf, sq_comm a, sq_shift] at h
  simp only [sq_self, map_one, sub_self, mul_zero, one_pow, one_mul, zero_add] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) le_rfl)
  rw [sq_via_inf a b]
  exact le_add_of_nonneg_right (sq_ge_zero ..)

private theorem le_of_mass {c : ℝ} (h : B.mass X ≤ algebraMap ℝ _ c)
    (k : sq a b = 0) : a ≤ b := by
  by_contra l
  obtain ⟨r, p, hr⟩ := D_gain l
  let t := (|c|+1) / r
  have ord := algebraMap_strictMono (α := ℝ) (RealGerm B.U)
  have pt : 0 < algebraMap ℝ (RealGerm B.U) t := by
    simpa using ord (by unfold t; positivity : 0 < t)
  have hx := D_young a b t
  rw [k, mul_zero, zero_add] at hx
  have low : c < 2 * t * r := by
    rw [mul_assoc, show t * r = |c|+1 from div_mul_cancel₀ _ p.ne']
    linarith [le_abs_self c, abs_nonneg c]
  apply (ord low).not_ge
  rw [map_mul, map_mul, map_ofNat]
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans (hx.trans h)

/-- At finite mass, squared distance separates. -/
theorem sq_eq_zero_iff_of_mass_le {c : ℝ} (h : B.mass X ≤ algebraMap ℝ _ c) :
    sq a b = 0 ↔ a = b :=
  ⟨fun k => le_antisymm (le_of_mass h k) (le_of_mass h ((sq_comm b a).trans k)),
    by rintro rfl; exact sq_self _⟩
