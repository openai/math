module

public import OAI.NumberTheory.Langlands.DegreesPair
public import OAI.NumberTheory.Langlands.Concave.ConcaveSame
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Pointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Basic pair lemmas: scaling, swapping, congruence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {X : Type*} [PseudoMetricSpace X] {a b c : ℝ}

namespace Concave
variable (f : Concave X)

@[simp] lemma scale_dom (ha : 0 < a) : (f.scale a ha).dom = f.dom := rfl

@[simp] lemma scale_apply (ha : 0 < a) (x : X) : f.scale a ha x = a * f x := rfl

private lemma scale_aux (ha : 0 < a) (t : ℝ) (x y : X) :
    f.scale a ha y - dist x y ^ 2 / (2 * t) = a * (f y - dist x y ^ 2 / (2 * (a * t))) := by
  rw [scale_apply]
  field_simp

lemma M_scale (ha : 0 < a) (t : ℝ) (x : X) :
    (f.scale a ha).M t x = a * f.M (a * t) x := by
  unfold M
  simp only [scale_aux, scale_dom]
  refine (congrArg sSup ?_).trans (Real.sSup_smul_of_nonneg ha.le _)
  exact (Set.image_image (a * ·) _ _).symm

lemma prox_scale (ha : 0 < a) (t : ℝ) (x : X) :
    (f.scale a ha).prox t x = f.prox (a * t) x := by
  unfold prox
  simp only [M_scale, scale_aux, scale_dom, mul_right_inj' ha.ne']

end Concave

namespace DegreePair

variable (D : DegreePair X)

/-- Swap the axes. -/
def swap : DegreePair X := ⟨D.v, D.h, Set.inter_comm .. ▸ D.nonempty⟩

@[simp] lemma swap_h : D.swap.h = D.v := rfl
@[simp] lemma swap_v : D.swap.v = D.h := rfl
@[simp] lemma swap_swap : D.swap.swap = D := rfl
@[simp] lemma swap_dom : D.swap.dom = D.dom := Set.inter_comm ..

lemma mix_apply_pos (a b : ℝ) (x : X) :
    D.mix a b x = pos a * D.h x + pos b * D.v x := rfl

lemma mix_swap (a b : ℝ) : (D.swap.mix a b).Same (D.mix b a) :=
  ⟨D.swap_dom, fun _ _ => add_comm ..⟩

@[simp] lemma surplus_swap (a b : ℝ) (x : X) :
    D.swap.surplus a b x = D.surplus b a x := by
  unfold surplus
  rw [(D.mix_swap a b).M, swap_h, swap_v]
  ring

lemma mix_scale (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    (D.mix (c * a) (c * b)).Same ((D.mix a b).scale c hc) := by
  refine ⟨rfl, fun x _ => ?_⟩
  rw [Concave.scale_apply, D.mix_apply (mul_pos hc ha) (mul_pos hc hb), D.mix_apply ha hb]
  ring

lemma M_mix_scale (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (x : X) :
    (D.mix (c * a) (c * b)).M 1 x = c * (D.mix a b).M c x := by
  rw [(D.mix_scale hc ha hb).M, Concave.M_scale, mul_one]

lemma prox_mix_scale (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (x : X) :
    (D.mix (c * a) (c * b)).prox 1 x = (D.mix a b).prox c x := by
  rw [(D.mix_scale hc ha hb).prox, Concave.prox_scale, mul_one]

lemma surplus_scale (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (x : X) :
    D.surplus (c * a) (c * b) x =
      c * ((D.mix a b).M c x - a * D.h.M (c * a) x - b * D.v.M (c * b) x) := by
  unfold surplus
  rw [D.M_mix_scale hc ha hb]
  ring

structure Same (E : DegreePair X) : Prop where
  h : D.h.Same E.h
  v : D.v.Same E.v

@[refl] lemma Same.refl : D.Same D := ⟨by rfl, by rfl⟩

variable {D} {E F : DegreePair X} {χ A : ℝ}

@[symm] lemma Same.symm (e : D.Same E) : E.Same D := ⟨e.h.symm, e.v.symm⟩

lemma Same.trans (e : D.Same E) (f : E.Same F) : D.Same F := ⟨e.h.trans f.h, e.v.trans f.v⟩

lemma Same.dom (e : D.Same E) : D.dom = E.dom := congrArg₂ _ e.h.1 e.v.1

lemma Same.mix (e : D.Same E) (a b : ℝ) : (D.mix a b).Same (E.mix a b) := by
  refine ⟨e.dom, fun x hx => ?_⟩
  rw [mix_apply_pos, mix_apply_pos, e.h.2 hx.1, e.v.2 hx.2]

lemma Same.surplus (e : D.Same E) (a b : ℝ) (x : X) : D.surplus a b x = E.surplus a b x := by
  rw [DegreePair.surplus, DegreePair.surplus, (e.mix a b).M, e.h.M, e.v.M]

lemma Same.hasReserve (e : D.Same E) (h : D.HasReserve χ) : E.HasReserve χ :=
  fun _ _ ha hb x => (h ha hb x).trans_eq (e.surplus ..)

lemma Same.hasError (e : D.Same E) (h : D.HasError A) : E.HasError A :=
  fun _ _ ha hb x => (h ha hb x).trans_eq (e.surplus ..)

lemma HasReserve.swap (h : D.HasReserve χ) : D.swap.HasReserve χ := by
  intro a b ha hb x
  rw [surplus_swap, mul_comm a]
  exact h hb ha x

lemma HasError.swap (h : D.HasError A) : D.swap.HasError A := by
  intro a b ha hb x
  rw [surplus_swap, add_comm]
  exact h hb ha x

lemma HasReserve.mono (h : D.HasReserve χ) (h' : A ≤ χ) : D.HasReserve A :=
  fun _ _ ha hb x =>
    (mul_le_mul_of_nonneg_left h' (mul_pos ha hb).le).trans (h ha hb x)

lemma HasError.mono (h : D.HasError A) (h' : A ≤ χ) : D.HasError χ :=
  fun _ _ ha hb x => le_trans (by gcongr) (h ha hb x)

lemma HasReserve.error_of_le (h : D.HasReserve χ) (hA : 0 ≤ A) (h' : -χ ≤ 4*A) :
    D.HasError A := by
  intro a b ha hb x
  refine le_trans ?_ (h ha hb x)
  nlinarith [mul_le_mul_of_nonneg_left h' (mul_pos ha hb).le,
    mul_nonneg hA (sq_nonneg (a - b))]

lemma HasReserve.error (h : D.HasReserve χ) : D.HasError (max 0 (-χ/4)) :=
  h.error_of_le (le_max_left ..) (by linarith [le_max_right 0 (-χ/4)])

lemma reserve_zero : D.HasReserve 0 ↔ D.HasError 0 := by
  simp [HasReserve, HasError]

end DegreePair
end OAI.NumberTheory.Langlands
