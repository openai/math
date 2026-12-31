module

public import OAI.NumberTheory.Langlands.Price.Highland.Haze
public import OAI.NumberTheory.Langlands.Price.Expansion
import OAI.NumberTheory.Langlands.Price.Scale

/-!
# Mass and coefficient estimates at fixed and zoom scales
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Highland

open Complex (I)
open Filter Topology Set

structure Belt (D : ℕ) where
  α : ℝ
  B : ℝ → ℝ
  grows : Growth D α B

def belt (D : ℕ) : Belt D :=
  ⟨_,_,(growth D).choose_spec.choose_spec⟩

def stretch (D : ℕ) (A r : ℝ) : ℝ :=
  Real.exp ((belt D).B A / (belt D).α * r^(belt D).α)

def band (D : ℕ) : ℝ := Expansion.cost D (2/(1/2)) * Real.exp D

def toll (D : ℕ) (A : ℝ) : ℝ := band D * stretch D A 1

variable {C : TriCat.{0}} {P : ℂ → Price C} {F : C → Polynomial ℂ} {D d : ℕ} {A Y : ℝ}

lemma band_pos : 0 < band D := mul_pos (Expansion.cost_pos ..) (Real.exp_pos _)
lemma stretch_pos {r} : 0 < stretch D A r := Real.exp_pos _
lemma toll_pos : 0 < toll D A := mul_pos band_pos stretch_pos

def alt (t : ℝ) : ℂ := ⟨0,t⟩

lemma north : I ∈ uhp := by simp [uhp]
lemma above {t : ℝ} (h : 0 < t) : alt t ∈ uhp := h

lemma scale_alt (δ t : ℝ) : (δ : ℂ) * alt t = alt (δ*t) := by
  apply Complex.ext <;> simp [alt]

lemma scale_north (δ : ℝ) : (δ : ℂ) * I = alt δ := by
  apply Complex.ext <;> simp [alt]

variable {δ t r : ℝ}

lemma norm_alt (h : 0 < t) : ‖alt t‖ = t := by
  simp [← scale_north,abs_of_pos h]

lemma alt_mass (h : 0 < t) (s : 0 < δ) (X : C) :
    (P (alt (δ*t))).mass X = (δ*t)^d * (zoom P d δ (alt t)).mass X := by
  rw [zoom_mass (above h) s, norm_alt h, scale_alt, mul_inv_cancel_left₀ (by positivity)]

lemma north_mass (h : 0 < δ) (X : C) :
    (P (alt δ)).mass X = δ^d * (zoom P d δ I).mass X := by
  rw [zoom_mass north h, scale_north, Complex.norm_I,mul_one,mul_inv_cancel_left₀ (by positivity)]

lemma mass_bridge (p : Drop P F D d Y A)
    (s : 0 < δ) (h : δ ≤ t) (c : t/Y ≤ r) (X : C) :
    (P (alt t)).mass X ≤ stretch D A r * t^d * (zoom P d δ I).mass X := by
  have tp := s.trans_le h
  have yp := p.y_pos
  have g := (belt D).grows
  have m : stretch D A (t/Y) ≤ stretch D A r := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) c g.pos.le)
      (div_nonneg (zero_le_one.trans (g.bound _)) g.pos.le))
  calc
    _ ≤ ((t/δ)^d * stretch D A (t/Y)) * (P (alt δ)).mass X := g.rise p s h X
    _ = stretch D A (t/Y) * t^d * (zoom P d δ I).mass X := by
      rw [north_mass (d := d) s,div_pow]; field_simp
    _ ≤ _ := by gcongr; exact (zoom P d δ I).mass_nonneg X

lemma coeff_magnitude (p : Drop P F D d Y A)
    (h : 0 < t) (X : C) (k : ℕ) :
    t^k * ‖(F X).coeff k‖ ≤ band D * (P (alt t)).mass X := by
  have m {z : ℂ} (hz : z ∈ Metric.closedBall I (1/2)) : z ∈ uhp := by
    have b := (Complex.im_le_norm (I-z)).trans
      (show ‖I-z‖ ≤ 1/2 by rw [← dist_eq_norm,dist_comm]; exact hz)
    simp at b
    change 0 < z.im
    linarith
  rw [show t^k * _ = ‖(Expansion.pull 0 t (F X)).coeff k‖ by
        simp [Expansion.coeff_scale, abs_of_pos h, mul_comm],
      band, mul_assoc]
  refine Expansion.disk_coeff ((Expansion.deg ..).trans (p.poly.deg X)) (by norm_num)
    (le_of_eq Complex.norm_I) (fun z hz => ?_) k
  rw [Expansion.eval,zero_add,p.poly.eval (scale_in h (m hz))]
  have l : ‖(t : ℂ)*z - alt t‖ ≤ (1/2) * (alt t).im := by
    rw [← scale_north, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h.le, scale_north,mul_comm (1/2)]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz) h.le
  have c := p.vertical.close_small (above h) le_rfl l
  rw [show 2*(D : ℝ)*(1/2) = D by ring] at c
  exact ((P _).norm_Z_le_mass X).trans (c.mass X)

def tight (δ : ℝ) (d : ℕ) (p : Polynomial ℂ) (k : ℕ) : ℂ :=
  δ^k / (δ : ℂ)^d * p.coeff k

lemma coeff_tight (p : Drop P F D d Y A)
    (s : 0 < δ) (h : 0 < t) (X : C) (k : ℕ) :
    t^k * ‖tight δ d (F X) k‖ ≤ band D * (t^d * (zoom P d δ (alt t)).mass X) := by
  apply le_of_mul_le_mul_left _ (pow_pos s d)
  have e := coeff_magnitude p (mul_pos s h) X k
  rw [alt_mass (d := d) h s,mul_pow,mul_pow] at e
  convert e using 1 <;> try rfl
  · simp only [tight,norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg s.le]
    field_simp
  · ring

lemma coeff_fixed (p : Drop P F D d Y A)
    (s : 0 < δ) (h : δ ≤ Y) (X : C) (k : ℕ) :
    Y^k * ‖(F X).coeff k‖ ≤ toll D A * Y^d * (zoom P d δ I).mass X := by
  apply (coeff_magnitude p p.y_pos X k).trans
  simp only [toll,mul_assoc (band D)]
  exact mul_le_mul_of_nonneg_left (mass_bridge p s h (div_self (ne_of_gt p.y_pos)).le X)
    band_pos.le

end OAI.NumberTheory.Langlands.Price.Highland
