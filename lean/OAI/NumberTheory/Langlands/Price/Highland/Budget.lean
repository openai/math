module

public import OAI.NumberTheory.Langlands.Price.Highland.Shore
public import OAI.NumberTheory.Langlands.Price.Highland.Drift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import OAI.NumberTheory.Langlands.Price.Comparison

/-!
# Single envelope constant and mass tightening
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Highland

open Complex (I)
open Filter Topology Set
open CategoryTheory

variable {C : TriCat.{0}} {P : ℂ → Price C} {F : C → Polynomial ℂ} {D d : ℕ} {A Y : ℝ}
variable {N : TriCat.{0}} {Q : Price N} {L : C.Obj ⥤ N.Obj}
variable {a δ r : ℝ}

def coarseCost (D : ℕ) (A r : ℝ) : ℝ :=
  Real.exp D * stretch D A r

lemma coarse_pos : 0 < coarseCost D A r :=
  mul_pos (Real.exp_pos _) stretch_pos

lemma fixed_cost (p : Drop P F D d Y A) (h : ReadsBoundary P a Q L)
    (sp : 0 < δ) (sa : δ ≤ a) (ar : a/Y ≤ r) (X : C) :
    Q.mass (L.obj X) ≤ a^d * coarseCost D A r * (zoom P d δ I).mass X := by
  have ap := sp.trans_le sa
  apply (shore_mass p ap ap (div_self ap.ne').le h X).trans
  rw [mul_one]
  exact (mul_le_mul_of_nonneg_left (mass_bridge p sp sa ar X)
    (Real.exp_pos _).le).trans_eq (by unfold coarseCost; ring)

lemma tiny_cost (p : Drop P F D d Y A) (h : ReadsBoundary P δ Q L)
    (sp : 0 < δ) (X : C) :
    (Q.scale (δ^d)⁻¹ 0).mass (L.obj X) ≤ Real.exp D * (zoom P d δ I).mass X := by
  rw [scale_mass _ (by positivity), inv_mul_le_iff₀ (pow_pos sp d)]
  apply (shore_mass p sp sp (div_self sp.ne').le h X).trans
  rw [north_mass (d := d) sp,mul_one,mul_left_comm]

def tax (D : ℕ) (A r : ℝ) : ℝ :=
  drift D A r * (max r 1)^(1-slope D) + 4 * skid D A * coarseCost D A r

structure Covers (D : ℕ) (A r b : ℝ) : Prop where
  one : 1 ≤ b
  carry : stretch D A 1 ≤ b
  coeff : toll D A ≤ b
  tiny : Real.exp D ≤ b
  boundary : Real.exp (D*r) ≤ b
  error : drift D A r ≤ b
  phase : skid D A ≤ b
  mass : tax D A r ≤ b

lemma exists_budget : ∃ b, Covers D A r b := by
  refine ⟨max (max (max 1 (stretch D A 1)) (max (toll D A) (Real.exp D)))
    (max (max (Real.exp (D*r)) (drift D A r)) (max (skid D A) (tax D A r))), ?_⟩
  constructor <;> simp

def plan : PeakConstants where
  γ := slope
  bound D A r := (@exists_budget D A r).choose
  pos _ := slope_pos
  le_one _ := slope_le
  one_le _ _ _ := exists_budget.choose_spec.one

lemma covers : Covers D A r (plan.bound D A r) := exists_budget.choose_spec

variable {R : Price C}

private lemma upcharge {d K : ℝ} (nn : 0 ≤ K) (exactL : TriCat.Exact L)
    (l : R.Sends Q L d) (e : 0 ≤ d)
    (c : ∀ X, ‖Q.Z (L.obj X)‖ ≤ K * R.mass X) (X : C) :
    Q.mass (L.obj X) ≤ K * R.mass X + 4 * d * Q.mass (L.obj X) := by
  by_cases h : d < 1/2
  · have b := Real.abs_cos_sub_cos_le 0 (Real.pi * d)
    simp [abs_of_nonneg e, abs_of_pos Real.pi_pos] at b
    have m : 1 - Real.cos (Real.pi * d) ≤ 4*d :=
      (le_abs_self _).trans (b.trans (mul_le_mul_of_nonneg_right Real.pi_le_four e))
    linarith [mul_le_mul_of_nonneg_right m (Q.mass_nonneg (L.obj X)),
      l.mass_upper exactL e h c X]
  · nlinarith [Q.mass_nonneg (L.obj X),mul_nonneg nn (R.mass_nonneg X)]

lemma at_budget {b : ℝ} (g : Covers D A r b) (ap : 0 < a)
    {q : ℝ} (qp : 0 < q) (qr : q ≤ r) (regular : R.Regular) (exactL : TriCat.Exact L)
    (hi : ∀ ⦃p X⦄, R.Ge p X → Q.Ge p (L.obj X))
    (lo : ∀ ⦃p X⦄, R.Low p X → Q.Low (p + skid D A * q^slope D) (L.obj X))
    (charge : ∀ X, ‖Q.Z (L.obj X) - a^d * R.Z X‖ ≤ a^d * (drift D A r * q) * R.mass X)
    (mass : ∀ X, Q.mass (L.obj X) ≤ a^d * coarseCost D A r * R.mass X) :
    R.FixedWidth Q L d a (b * q^slope D) (b*q) := by
  have t : 0 ≤ drift D A r := drift_pos.le
  have e : 0 ≤ skid D A := skid_pos.le
  have nn := mul_nonneg e (Real.rpow_nonneg qp.le (slope D))
  constructor
  · intro p X h
    simpa using regular.map_high (d := 0) exactL mass (by simpa) h
  · intro p X h
    exact Q.low_mono (lo h) (by gcongr; exact g.phase)
  · intro X
    have m := R.mass_nonneg X
    have c (Y : C) : ‖Q.Z (L.obj Y)‖ ≤ a^d * (1 + drift D A r * q) * R.mass Y := by
      calc
        _ ≤ _ := norm_le_norm_sub_add _ (a^d * R.Z Y)
        _ ≤ a^d * (drift D A r * q) * R.mass Y + a^d * R.mass Y := by
          rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ap.le]
          exact add_le_add (charge Y)
            (mul_le_mul_of_nonneg_left (R.norm_Z_le_mass Y) (by positivity))
        _ = _ := by ring
    have s : R.Sends Q L (skid D A * q^slope D) :=
      ⟨fun _ _ h _ l => hi h (l.trans_le (sub_le_self _ nn)), lo⟩
    have u : q ≤ (max r 1)^(1-slope D) * q^slope D := by
      calc
        q = q^(1-slope D) * q^slope D := by rw [← Real.rpow_add qp]; simp
        _ ≤ _ := by gcongr; exact sub_nonneg.mpr slope_le; exact qr.trans (le_max_left ..)
    calc
      _ ≤ _ := upcharge (by positivity) exactL s nn c X
      _ ≤ a^d * (1 + drift D A r * ((max r 1)^(1-slope D) * q^slope D)) * R.mass X
            + 4 * (skid D A * q^slope D) * (a^d * coarseCost D A r * R.mass X) := by
        gcongr
        exact mass X
      _ = a^d * (1 + tax D A r * q^slope D) * R.mass X := by unfold tax; ring
      _ ≤ _ := by gcongr; exact g.mass
  · intro X; apply (charge X).trans
    have := R.mass_nonneg X
    gcongr; exact g.error

end OAI.NumberTheory.Langlands.Price.Highland
