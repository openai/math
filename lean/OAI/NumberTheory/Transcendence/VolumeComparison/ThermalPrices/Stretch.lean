module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Test
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.Base
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Tight
import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Volume

/-!
# Hub stretch inequalities

Both cold and warm bounds use the same certificate:
teleport all modem legs to a site at hub coordinate ±R.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds PeriodBounds.ExactCosts

abbrev berth (M : PortLayout) (X : Type) (h : ℝ) : Layout Plane (X × M.port) :=
  M.scene (Side.east.hub h) X

def breadth (X : Type) [Fintype X] : ℝ :=
  Real.log (Fintype.card X)

theorem breadth_nonneg (X : Type) [Fintype X] [Nonempty X] : 0 ≤ breadth X :=
  Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := X))

def swell (M : PortLayout) (R : ℝ) : ℝ :=
  R + M.rad^2 / R

theorem bits_nat (X : Type) [Fintype X] :
    bits X * Real.log 2 = breadth X := by
  rw [bits_eq, Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  rfl

variable (M : PortLayout) {X : Type} [Fintype X] {R : ℝ}

theorem stretch (hR : 0 < R) (s : Side) (T : Matrix X M.port ℂ) :
    TP (M.scene (s.hub R) X) (vec T) (swell M R * bits M.port) := by
  classical
  have h : TP (M.scene (s.hub R) M.port) (vec (1 : Matrix M.port M.port ℂ))
      (TensorBound.far M R * bits M.port) := by
    simpa using! (Gen.thread_pulse M.net).tp s hR
  have h' := TensorBound.tp_mul (tp_site _ T) h
  rw [Matrix.mul_one, zero_add] at h'
  refine h'.mono (mul_le_mul_of_nonneg_right ?_ (bits_nonneg _))
  unfold TensorBound.far swell
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [div_mul_cancel₀ (M.rad^2) hR.ne']⟩

theorem water_eq [Nonempty X] (f : ValuationType) {t : ℝ} (P : f.Price t)
    (T : Matrix X M.port ℂ) (h : ℝ) :
    water f P M T h =
      Real.log (f.cost P (berth M X h) (vec T)) - (h + splash f t) * breadth X := by
  rw [water, dite_eq_left (inferInstance : Nonempty X)]
  rfl

variable [Nonempty X]
open Flat in
theorem stretch_cold {F : Type} [Field F] (B : ConicProfile F) (x : X × M.port → F)
    (hx : x ≠ 0) (hR : 0 < R) :
    B.log (berth M X R) x ≤ swell M R * breadth M.port := by
  have h : B.ρ (berth M X R) x ≤ _ :=
    B.tight.good.tp (stretch M hR .east (Matrix.of (fun i j => B.incl (x (i,j)))))
  have e := Real.log_le_log (B.pos _ hx) h
  rw [Real.log_rpow (by norm_num), mul_assoc, bits_nat] at e
  exact e

theorem berth_cold_anti {F : Type} [Field F] (B : ConicProfile F)
    (x : X × M.port → F) (hx : x ≠ 0) :
    Antitone fun h => B.log (berth M X h) x - h * breadth X := by
  let T := Matrix.of (fun i j => B.incl (x (i,j)))
  have ne : vec T ≠ 0 := fun h => hx (funext fun i => B.incl.injective (by
    rw [Pi.zero_apply,map_zero]; exact congrFun h i))
  have p : Isometry Side.east.hub := Isometry.of_dist_eq fun _ _ => Side.dist_hub ..
  intro a b hab
  simpa only [OAI.NumberTheory.Transcendence.PeriodRelations.Score.ray, OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_const _ _ ne, add_zero] using!
    OAI.NumberTheory.Transcendence.PeriodRelations.Score.ray_anti B.tight p (A := T) (M := M.bank)
      (by rintro e; exact ne (e ▸ rfl)) (fun _ => .const _ 0) hab

theorem stretch_water [DecidableEq X] {t c : ℝ} (P : Thermal t)
    (T : Matrix X M.port ℂ) (U : Matrix M.port X ℂ)
    (heq : T * U = 1) (hc : Op U (Real.exp c))
    (hR : 0 < R) (h : ℝ) :
    R * breadth X - (swell M R * breadth M.port + t * c)
      ≤ water .arch P M T h := by
  let p := Side.east.hub h
  let q := Side.west.hub R
  let L := (Layout.atom p X).prod (Layout.atom q X)
  have ne : vec (1 : Matrix X X ℂ) ≠ 0 := by
    intro h
    obtain ⟨i⟩ := (inferInstance : Nonempty X)
    simpa [vec] using congrFun h (i,i)
  have diag : P.log L (vec 1) = (dist p q + t/2) * breadth X := by
    have e : P.ρ L (vec 1) ^ (dist p q + t/2)⁻¹ = Fintype.card X := by
      simpa using P.diag_pair p q (1 : X → ℂ)
    have := P.tpos
    rw [Thermal.log, breadth, ← e, Real.log_rpow (P.pos _ ne),
      mul_inv_cancel_left₀ (by positivity : dist p q + t/2 ≠ 0)]
  have tp := tp_transpose (stretch M hR .west U.transpose)
  rw [Matrix.transpose_transpose] at tp
  have up := P.log_kernel_right tp hc (Layout.atom p X) (A := T) (heq ▸ ne)
  rw [heq, diag, mul_assoc (swell M R), bits_nat] at up
  rw [water_eq]
  change _ ≤ P.log ((Layout.atom p X).prod M.bank) (vec T) - (h+t/2) * _
  have d : h + R ≤ dist p q := by
    unfold p
    rw [show q = Side.east.hub (-R) by simp [q,Side.hub,Side.sign], Side.dist_hub]
    simp only [sub_neg_eq_add]
    exact le_abs_self _
  linarith only [up, mul_le_mul_of_nonneg_right d (breadth_nonneg X)]

end OAI.NumberTheory.Transcendence.VolumeComparison
