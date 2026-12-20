module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Transport

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {F : Type*} [Field F] {E : WeierstrassCurve F}

variable {P Q : Pt E}


open Pt

structure Hinge (E : WeierstrassCurve F) : Prop where
  a₃ : E.a₃ = 0
  a₄ : E.a₄ = 0
  a₆ : E.a₆ = 0

def Root (E : WeierstrassCurve F) (α : F) : Prop := α^2 + E.a₁*α - E.a₂ = 0

namespace Hinge
variable {x y α : F}

def ray (P : Pt E) : F := P.y / P.x
def dial (α : F) (P : Pt E) : F := P.x / (P.y - α*P.x)
def char (α : F) (P : Pt E) : F := 1 + (2*α+E.a₁)*dial α P

@[simp] lemma dial_zero (α : F) : dial α (0 : Pt E) = 0 := by simp [dial]
@[simp] lemma char_zero (α : F) : char α (0 : Pt E) = 1 := by simp [char]

variable (s : Hinge E)
include s

lemma singular : ¬E.toAffine.Nonsingular 0 0 := by
  simp [toAffine, Affine.nonsingular_zero, s.a₃, s.a₄]

lemma eqn_hinge (he : E.toAffine.Equation x y) :
    y^2 + E.a₁*x*y = x^3 + E.a₂*x^2 := by
  simpa [toAffine,s.a₃,s.a₄,s.a₆] using (Affine.equation_iff ..).mp he

lemma y_zero (he : E.toAffine.Equation x y) (hx : x = 0) : y = 0 := by
  simpa [hx] using s.eqn_hinge he

lemma smooth (he : E.toAffine.Equation x y) (hx : x ≠ 0) :
    E.toAffine.Nonsingular x y := by
  refine (Affine.nonsingular_iff' ..).mpr ⟨he,?_⟩
  simp only [toAffine,s.a₃,s.a₄]
  by_contra! hn
  apply pow_ne_zero 3 hx
  linear_combination -x*hn.1 - y*hn.2 + 2*s.eqn_hinge he

lemma x_ne (hp : P ≠ 0) : P.x ≠ 0 := by
  intro h
  apply s.singular
  simpa only [h,s.y_zero (ns hp).1 h] using ns hp

lemma y_ray (hp : P ≠ 0) : P.y = ray P * P.x := (div_mul_cancel₀ _ (s.x_ne hp)).symm

lemma x_ray (hp : P ≠ 0) : P.x = ray P^2 + E.a₁*ray P - E.a₂ := by
  have he := s.eqn_hinge (ns hp).1
  rw [s.y_ray hp] at he
  apply mul_right_cancel₀ (pow_ne_zero 2 (s.x_ne hp))
  linear_combination -he

lemma chord_ray {m} (h : Chord P Q m) :
    (ray P + ray Q + E.a₁) * (m - ray P) = Q.x := by
  have hc := h.cross
  have ht := h.through
  rw [s.y_ray h.left, s.y_ray h.right] at hc ht
  rw [s.a₃,s.a₄] at hc
  apply mul_right_cancel₀ (s.x_ne h.left)
  linear_combination hc + ray Q * ht + P.x * s.x_ray h.left + Q.x * s.x_ray h.right

lemma ray_add {m} (h : Chord P Q m) : ray (P+Q) = ray P + ray Q - m := by
  have hx : (P+Q).x = (m - ray P)*(m - ray Q) := by
    linear_combination h.x_add + s.chord_ray h - s.x_ray h.left
  apply mul_right_cancel₀ (s.x_ne h.ne)
  rw [← s.y_ray h.ne, h.y_add, hx, s.y_ray h.left, s.a₃]
  linear_combination (ray P-m) * s.chord_ray h.symm

lemma ray_neg (hp : P ≠ 0) : ray (-P) = -ray P - E.a₁ := by
  apply mul_right_cancel₀ (s.x_ne (neg_ne_zero.mpr hp))
  rw [← s.y_ray (neg_ne_zero.mpr hp), y_neg hp, x_neg, s.y_ray hp, s.a₃]; ring

lemma dial_eq (α : F) (hp : P ≠ 0) : dial α P = (ray P - α)⁻¹ := by
  rw [dial, s.y_ray hp, ← sub_mul, div_mul_eq_div_div_swap, div_self (s.x_ne hp), one_div]

variable (hα : Root E α)
include hα

lemma ray_sub_ne (hp : P ≠ 0) : ray P - α ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  apply s.x_ne hp
  rw [s.x_ray hp,h]
  exact hα

lemma dial_ne (hp : P ≠ 0) : dial α P ≠ 0 := by
  rw [s.dial_eq _ hp]
  exact inv_ne_zero (s.ray_sub_ne hα hp)

lemma dial_add (P Q : Pt E) :
    dial α (P+Q) = dial α P + dial α Q + (2*α+E.a₁)*dial α P*dial α Q := by
  by_cases hp : P = 0
  · simp [hp]
  by_cases hq : Q = 0
  · simp [hq]
  rw [s.dial_eq _ hp, s.dial_eq _ hq]
  have hu := s.ray_sub_ne hα hp
  have hv := s.ray_sub_ne hα hq
  symm
  calc
    _ = (ray P + ray Q + E.a₁) / ((ray P-α)*(ray Q-α)) := by field_simp; ring
    _ = _ := by
      by_cases ha : P+Q = 0
      · rw [ha,dial_zero,add_eq_zero_iff_eq_neg.mp ha, s.ray_neg hq]
        ring
      obtain ⟨m,h⟩ := exists_chord hp hq ha
      rw [s.dial_eq _ ha, ← one_div, div_eq_div_iff (mul_ne_zero hu hv) (s.ray_sub_ne hα ha),
        s.ray_add h]
      unfold Root at hα
      linear_combination -s.chord_ray h - s.x_ray hq - hα

lemma cusp (hc : 2*α+E.a₁ = 0) {n : ℕ} (hn : (n:F) ≠ 0)
    (h : n • P = 0) : P = 0 := by
  by_contra hp
  have hd (m : ℕ) : dial α (m • P) = m * dial α P := by
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, s.dial_add hα, hc, ih, Nat.cast_succ]; ring
  apply mul_ne_zero hn (s.dial_ne hα hp)
  rw [← hd,h,dial_zero]

lemma char_add (P Q : Pt E) : char α (P+Q) = char α P * char α Q := by
  unfold char
  rw [s.dial_add hα]
  ring

lemma char_injective (hn : 2*α+E.a₁ ≠ 0) : Function.Injective (char α : Pt E → F) := by
  intro P Q h
  apply sub_eq_zero.mp
  by_contra hp
  have he : char α (P-Q) = 1 := by
    rw [sub_eq_add_neg,s.char_add hα,h,← s.char_add hα,add_neg_cancel,char_zero]
  unfold char at he
  exact mul_ne_zero hn (s.dial_ne hα hp) (by linear_combination he)

lemma char_nsmul (P : Pt E) (n : ℕ) : char α (n • P) = char α P ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,s.char_add hα,ih,pow_succ]

omit hα in
lemma char_swap (P : Pt E) : char (-α-E.a₁) P = char α (-P) := by
  by_cases hp : P = 0
  · simp [hp]
  unfold char
  rw [s.dial_eq _ hp, s.dial_eq _ (neg_ne_zero.mpr hp), s.ray_neg hp,
    show -ray P-E.a₁-α = -(ray P - (-α-E.a₁)) by ring, inv_neg]
  ring

omit s hα in
lemma char_map {B : WeierstrassCurve F} (f : F →+* F) (hf : E.map f = B)
    (P : Pt E) : char (f α) (Pt.map f hf P) = f (char α P) := by
  subst B
  simp [char,dial,map_ofNat]

lemma froben_split (hn : 2*α+E.a₁ ≠ 0) (f : F →+* F) (hf : E.map f = E)
    {q : ℕ} (hq : ∀ x, f x = x^q) (hs : f α = α) (P : Pt E) :
    Pt.map f hf P = q • P := by
  apply s.char_injective hα hn
  rw [s.char_nsmul hα, ← hq, ← char_map _ hf, hs]

lemma froben_nonsplit (hn : 2*α+E.a₁ ≠ 0) (f : F →+* F) (hf : E.map f = E)
    {q : ℕ} (hq : ∀ x, f x = x^q) (hs : f α = -α-E.a₁) (P : Pt E) :
    Pt.map f hf P = -(q • P) := by
  rw [← neg_eq_iff_eq_neg]
  apply s.char_injective hα hn
  rw [s.char_nsmul hα, ← hq, ← char_map _ hf, hs, s.char_swap]

end Hinge
end OAI.NumberTheory.RankCircuits.XL.Reef
