module

public import OAI.NumberTheory.Langlands.LMS.LMSHeightDefs
import Mathlib.Tactic.FieldSimp

/-!
# Calculus of quadratic certificates

Used to link generic certification to certification at arbitrary finite
places and references.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Height

variable {C : Ac} [Tensor C] [Rows C] {I : Type*} {G : LMS C} {L : I → LMS C}

abbrev TestFn (G : LMS C) (L : I → LMS C) (V : Type*) :=
  ∀ {A}, (∀ i, L i A) → G A → V

/-- Same as `Certificates`, for an arbitrary function. -/
structure Jets (f : TestFn G L EReal) where
  cert {A} : (∀ i, L i A) → G A → ℝ → ℝ → Prop
  get {A} (z : ∀ i, L i A) (x : G A) {b : ℝ} (h : f z x < b) :
    ∃ c, 0 ≤ c ∧ cert z x b c
  bound {A} {z : ∀ i, L i A} {x : G A} {b c} (h : cert z x b c)
      (y : G A) (hy : rk y = rk x) :
    f z y ≤ ↑(b + c * dist x y ^ 2)
  act {A B} {z : ∀ i, L i A} {x : G A} {b c} (h : cert z x b c) (e : A.Iso B) :
    cert (fun i => (L i).act e (z i)) (G.act e x) b c
  double {A} {z : ∀ i, L i A} {x : G A} {b c} (h : cert z x b c) :
    cert (fun i => (L i).mul (z i) (z i)) (G.mul x x) (2 * b) c
  scale {A} {z : ∀ i, L i A} {x : G A} {b c} (h : cert z x b c) {t : ℝ} (ht : 0 < t) :
    cert z (dilate t x) (t * b) (c / t)


theorem jets_iff {n : I → ℝ} {R : ∀ i, G.Solar (L i)}
    (H : Height G n L R) (s) :
    Nonempty (Jets (H.adjBar s)) ↔ Nonempty (H.Certificates s) := by
  constructor <;> rintro ⟨⟨a, b, c, d, e, f⟩⟩ <;> exact ⟨⟨@a, @b, @c, @d, @e, @f⟩⟩

/-- Lipschitz on rank fibers, with constants compatible with the operations.
Only squares matter. -/
structure Radius (g : TestFn G L ℝ) where
  r {A : Row C} : (∀ i, L i A) → ℝ
  lip {A} (z : ∀ i, L i A) (x y : G A) (hy : rk y = rk x) :
    g z y - g z x ≤ r z * dist x y
  act {A B} (z : ∀ i, L i A) (x : G A) (e : A.Iso B) :
    g (fun i => (L i).act e (z i)) (G.act e x) = g z x
  r_act {A B} (z : ∀ i, L i A) (e : A.Iso B) :
    r (fun i => (L i).act e (z i)) = r z
  double {A} (z : ∀ i, L i A) (x : G A) :
    g (fun i => (L i).mul (z i) (z i)) (G.mul x x) = 2 * g z x
  r_double {A} (z : ∀ i, L i A) :
    r (fun i => (L i).mul (z i) (z i)) ^ 2 = 2 * r z ^ 2
  scale {A} (z : ∀ i, L i A) (x : G A) {t : ℝ} (ht : 0 < t) :
    g z (dilate t x) = t * g z x

variable {f : TestFn G L EReal} {g : TestFn G L ℝ}

/-- Positive quadratic tradeoff. -/
private theorem young (r d : ℝ) {c : ℝ} (hc : 0 < c) :
    r * d ≤ r ^ 2 / (4 * c) + c * d ^ 2 := by
  field_simp
  linarith only [sq_nonneg (r - 2 * c * d)]

/-- Certificates survive compatible Lipschitz adjustments. -/
def Jets.add (J : Jets f) (K : Radius g) :
    Jets (fun z x => f z x + ↑(g z x)) where
  cert z x b c :=
    ∃ a d e, J.cert z x a d ∧ 0 < e ∧ c = d + e ∧
      a + g z x + K.r z ^ 2 / (4 * e) ≤ b
  get := by
    intro A z x b h
    rw [← EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _)), ← EReal.coe_sub] at h
    obtain ⟨a, ha, hlt⟩ := EReal.exists_between_coe_real h
    obtain ⟨d, hd, hx⟩ := J.get z x ha
    let δ := b - g z x - a
    have hδ : 0 < δ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hlt)
    let e := (K.r z ^ 2 + 1) / (4 * δ)
    have he : 0 < e := by unfold e; positivity
    refine ⟨_, add_nonneg hd he.le, _, _, _, hx, he, rfl, ?_⟩
    suffices K.r z ^ 2 / (4 * e) ≤ δ by unfold δ at this; linarith only [this]
    have eq : e * (4 * δ) = K.r z ^ 2 + 1 := div_mul_cancel₀ _ (by positivity)
    rw [div_le_iff₀ (by positivity : 0 < 4 * e)]
    linarith only [eq]
  bound := by
    rintro A z x b _ ⟨a, d, e, hx, he, rfl, h⟩ y hy
    refine (add_le_add (J.bound hx y hy) le_rfl).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith only [K.lip z x y hy, young (K.r z) (dist x y) he, h]
  act := by
    rintro A B z x b _ ⟨a, d, e, hx, he, rfl, h⟩ i
    exact ⟨_, _, _, J.act hx i, he, rfl, by rwa [K.act, K.r_act]⟩
  double := by
    rintro A z x b _ ⟨a, d, e, hx, he, rfl, h⟩
    refine ⟨_, _, _, J.double hx, he, rfl, ?_⟩
    rw [K.double, K.r_double, mul_div_assoc]
    linarith only [h]
  scale := by
    rintro A z x b _ ⟨a, d, e, hx, he, rfl, h⟩ t ht
    refine ⟨_, _, _, J.scale hx ht, div_pos he ht, add_div .., ?_⟩
    have eq : K.r z ^ 2 / (4 * (e / t)) = t * (K.r z ^ 2 / (4 * e)) := by field_simp
    rw [K.scale z x ht, eq, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left h ht.le

end OAI.NumberTheory.Langlands.LMS.Height
