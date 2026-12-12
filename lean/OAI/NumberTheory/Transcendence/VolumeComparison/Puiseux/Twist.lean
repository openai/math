module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Growth

/-!
# Twisting, for root rotations

Cf. `MumfordTate.Laurent.Basic` rescaling in one variable.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

open HahnSeries

variable {J K X Y : Type} [Fintype J]

section Ring

variable [CommRing K] (u : J → Kˣ)

/-- Multiply coefficient i by the monomial at u. -/
def twistFn (f : Puiseux J K) : Puiseux J K where
  coeff i := (mon u i).val * f.coeff i
  isPWO_support' := f.isPWO_support.mono (fun _ hi => right_ne_zero_of_mul hi)

theorem coeff_twistFn (f : Puiseux J K) (i) :
    (twistFn u f).coeff i = (mon u i).val * f.coeff i := rfl

def twist : Puiseux J K →+* Puiseux J K where
  toFun := twistFn u
  map_zero' := by ext; simp [coeff_twistFn]
  map_one' := by
    classical
    ext i
    by_cases hi : i = 0 <;> simp [coeff_twistFn, coeff_one, hi]
  map_add' _ _ := by ext; simp [coeff_twistFn, mul_add]
  map_mul' f g := by
    ext i
    obtain ⟨s,⟨-,h⟩,-,t⟩ :=
      ((eventually_conv f g i).and (eventually_conv (twistFn u f) (twistFn u g) i)).exists
    rw [t, coeff_twistFn, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have H : mon u i = mon u a * mon u (i-a) := by
      simp only [mon, ← Finset.prod_mul_distrib, ← zpow_add, Pi.sub_apply, add_sub_cancel]
    rw [coeff_twistFn, coeff_twistFn, H, Units.val_mul, mul_mul_mul_comm]

@[simp] theorem coeff_twist (f : Puiseux J K) (i) :
    (twist u f).coeff i = (mon u i).val * f.coeff i := rfl

@[simp] theorem support_twist (f : Puiseux J K) : (twist u f).support = f.support := by
  ext
  simp

theorem twist_single (i) (r) :
    twist u (single i r) = single i ((mon u i).val * r) := by
  classical
  ext d
  by_cases h : d = i <;> simp [h]

theorem coeffM_twist (M : Matrix X Y (Puiseux J K)) (i) :
    coeffM (M.map (twist u)) i = (mon u i).val • coeffM M i := rfl

variable {W : Type*} [NormedField W] (σ : K →+* W) (z : J → W)

theorem map_unit_mon (i) :
    σ (mon u i).val = mon (fun j => σ (u j)) i := by
  change ((Units.coeHom W) (Units.map σ.toMonoidHom (mon u i))) = _
  simp only [mon, map_prod, map_zpow]
  rfl

theorem norm_map_unit_mon (h : ∀ j, ‖σ (u j)‖ = 1) (i) :
    ‖σ (mon u i).val‖ = 1 := by
  rw [map_unit_mon]
  simp [mon, norm_prod, h]

theorem term_twist (f : Puiseux J K) (i) :
    term σ z (twist u f) i = term σ (fun j => σ (u j) * z j) f i := by
  rw [term, term, coeff_twist, map_mul, mul_comm (σ _), mul_assoc, map_unit_mon]
  simp only [mon, mul_zpow, Finset.prod_mul_distrib]

theorem eval_twist (f : Puiseux J K) :
    eval σ z (twist u f) = eval σ (fun j => σ (u j) * z j) f :=
  tsum_congr fun _ => term_twist ..

theorem evalM_twist (M : Matrix X Y (Puiseux J K)) :
    evalM σ z (M.map (twist u)) = evalM σ (fun j => σ (u j) * z j) M :=
  Matrix.ext fun _ _ => eval_twist ..

end Ring

open Arith

variable [Field K] (u : J → Kˣ)
variable {e : J → ℕ+} {m : J → ℤ} {M : Matrix X Y (Puiseux J K)}

theorem Pole.twist (h : Pole m M) : Pole m (M.map (twist u)) := by
  simpa only [pole_iff, Matrix.map_apply, support_twist] using h

variable [Fintype X] [Fintype Y]
variable {v : Option Nat.Primes} {σ : K →+* completedAt v} {b : ℝ} {h : J → ℝ}

theorem opNorm_coeff_twist (hu : ∀ j, ‖σ (u j)‖ = 1) (i) :
    opNorm v ((coeffM (M.map (twist u)) i).map σ) = opNorm v ((coeffM M i).map σ) := by
  have H (a : K) (A : Matrix X Y K) : (a • A).map σ = σ a • A.map σ :=
    Matrix.ext fun _ _ => map_mul σ _ _
  rw [coeffM_twist, H, opNorm_smul, norm_map_unit_mon u σ hu, one_mul]

theorem Guard.twist (hu : ∀ j, ‖σ (u j)‖ = 1) (hM : Guard e m v σ b h M) :
    Guard e m v σ b h (M.map (twist u)) := by
  intro i
  rw [opNorm_coeff_twist u hu]
  exact hM i

theorem Bulk.twist (hu : ∀ j, ‖σ (u j)‖ = 1) (hM : Bulk e m v σ b h M) :
    Bulk e m v σ b h (M.map (twist u)) :=
  hM.mono_cost le_rfl fun _ => by rw [fiberCost, opNorm_coeff_twist u hu]; exact le_rfl

end OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
