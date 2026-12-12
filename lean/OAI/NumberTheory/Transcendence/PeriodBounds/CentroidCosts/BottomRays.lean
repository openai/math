module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.QuantumKnots

/-!
# Mask bottom rays

*Arithmetic estimates* L12668ff (F.20); *p-adic Schanuel* L11394ff. Statement syntax.
Some speed calibration immediate from flask distance (used here).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT GateCosts
open scoped NNReal

section
variable {C Z L X A : Type} {Q : Type}

/-- Coordinates: complementary (f,b'), distinguished a+α(f)-U b'.
Decode to (f,a,b'). -/
def masked [AddCommGroup A] (α : X → A) (U : Equiv.Perm A) :
    ((X × A) × A) ≃ (X × A × A) where
  toFun v := (v.1.1, v.2 + U v.1.2 - α v.1.1, v.1.2)
  invFun v := ((v.1,v.2.2), v.2.1 + α v.1 - U v.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

/-- Layout change regrouping the bit and the mask. -/
def layout (Q : Type) : ((X × A × A) × Q) ≃ ((X × A × Q) × A) where
  toFun v := ((v.1.1, v.1.2.1, v.2), v.1.2.2)
  invFun v := ((v.1.1, v.1.2.1, v.2), v.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

end

variable [OperatorBounds] [Stabilize.{1,1}] [Digit]
    (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
    (n : ℕ)

variable {C Z L X A Q : Type}

local notation "P" X:max => Dome F.C F.Bin (F.page n X)

variable [Finite X] [Nonempty X] [Finite A] [Finite Q] [Nonempty Q]
variable [Finite L] [Nonempty L] [Finite C] [Nonempty C] [Finite Z] [Nonempty Z]

def blank (A : Type) [Finite A] [Nonempty A] (D : ℝ) : P A := F.flask n A (-D) 0

def classic (Q : Type) [Finite Q] [Nonempty Q] [AddCommGroup A]
    (D : ℝ) (s : X → A) : P (X × A × Q) :=
  run (F.mapG n (offset Q s)) (run (F.zipG n X (A × Q)) (
    (F.flask n X (-D) 0) ⊠
    (run (F.zipG n A Q) (F.flask n A (-D) 1 ⊠ F.flask n Q 1 1))))

/-- Two label registers in decoded coordinates. -/
def display (d : C × Z ≃ L) (x : P C) (z : P Z) : P L :=
  run (F.mapG n d) (run (F.zipG n C Z) (x ⊠ z))

def lowerRay {D : ℝ} (hD : 0 ≤ D) (d : C × Z ≃ L) : Ray (P L) where
  path t := F.display n d (F.flask n C (-D) 1) (F.flask n Z (-D-t) 1)
  speed := F.unit n * √(width Z)
  dist_eq s t := by
    have b (u : ℝ≥0) : -D - (u : ℝ) ≤ 1 := by linarith [u.coe_nonneg]
    rw [display, display, dist_run, dist_run, dist_pack_left]
    refine (sq_eq_sq₀ dist_nonneg (by have := F.unit_pos n; positivity)).mp ?_
    rw [F.dist_flask_sq _ _ (b _) (b _), mul_pow, mul_pow, Real.sq_sqrt (width_nonneg _),
      NNReal.dist_eq, sq_abs]
    ring

variable (Q) in
/-- Adjoin bit register, then regard mask as separate wire. -/
def backdrop [Nonempty A] (x : P (X × A × A)) :
    Dome F.C F.Bin (F.page n (X × A × Q) ◇ F.page n A) :=
  run (invG (F.zipG n _ _)) (F.display n (layout Q) x (F.flask n Q 1 1))

variable (X A Q) in
lemma isometry_backdrop [Nonempty A] : Isometry (F.backdrop n (X := X) (A := A) Q) := by
  refine Isometry.of_dist_eq fun _ _ => ?_
  simp [backdrop, display]

variable (X A Q) in
def floorRay [Nonempty A] {D : ℝ} (hD : 0 ≤ D) (d : C × Z ≃ X × A × A) :=
  (F.lowerRay n hD d).map (F.isometry_backdrop (X := X) (A := A) (Q := Q) n)

def bottomRay (X A Q : Type) [Finite X] [Nonempty X] [Finite A] [AddCommGroup A]
    [Finite Q] [Nonempty Q] {D : ℝ} (hD : 0 ≤ D) (α : X → A) (U : Equiv.Perm A) :=
  F.floorRay (X := X) (A := A) (Q := Q) n hD (masked α U)

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
