module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stability.Bound
public import Mathlib.Data.Set.Card

/-!
# Sharpness in finite probability spaces

For the standalone Paper 8 stability lemma. Take two-layer event
algebras and independent coin draws conditional on the layer,
as in the manuscript.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Stability

namespace Sharp

variable {U : Type*}

abbrev Pair (U : Type*) := Set U × Set U

def prob (s : Set U) := (s.ncard : ℝ) / (Set.univ : Set U).ncard

def weight (b : ℝ) (s : Pair U) := (1-b)*prob s.1 + b*prob s.2

variable [Finite U] [Nonempty U]


open Set

private theorem den : 0 < ((univ : Set U).ncard : ℝ) := by
  rw [ncard_univ]
  exact_mod_cast (Nat.card_pos (α := U))

private theorem inc : StrictMono (prob (U := U)) := by
  intro s t h
  exact (div_lt_div_iff_of_pos_right den).mpr (by exact_mod_cast ncard_lt_ncard h)

omit [Nonempty U] in
private theorem modular (s t : Set U) :
    prob (s ∪ t) + prob (s ∩ t) = prob s + prob t := by
  unfold prob
  rw [← add_div, ← add_div]
  congr 1
  exact_mod_cast ncard_union_add_ncard_inter s t

abbrev ranking (b : ℝ) (hb : b ∈ Ioo (0 : ℝ) 1) : Ranked (Pair U) where
  rk := weight b
  rk_strictMono := by
    rintro ⟨s,t⟩ ⟨s',t'⟩ h
    rcases h.le.1.eq_or_lt with e|l
    · change s = s' at e
      subst s'
      apply add_lt_add_right
      exact mul_lt_mul_of_pos_left (inc (lt_of_le_of_ne h.le.2 (by
        intro e; exact h.ne (Prod.ext rfl e)))) hb.1
    exact add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left (inc l) (sub_pos.mpr hb.2))
      (mul_le_mul_of_nonneg_left (inc.monotone h.le.2) hb.1.le)
  rk_sup_add_rk_inf s t := by
    change (1-b) * prob (s.1 ∪ t.1) + b * prob (s.2 ∪ t.2) +
      ((1-b)*prob (s.1 ∩ t.1)+ b*prob (s.2 ∩ t.2)) = _
    unfold weight
    linarith [congrArg ((1-b)*·) (modular s.1 t.1), congrArg (b*·) (modular s.2 t.2)]

omit [Finite U] [Nonempty U] in
private theorem zero : prob (∅ : Set U) = 0 := by simp [prob]

private theorem one : prob (univ : Set U) = 1 := div_self den.ne'

omit [Finite U] [Nonempty U] in
private theorem mul (s t : Set U) : prob (s ×ˢ t) = prob s * prob t := by
  unfold prob
  rw [div_mul_div_comm, ← univ_prod_univ, ncard_prod, ncard_prod]
  simp only [Nat.cast_mul]

omit [Finite U] [Nonempty U] in
private theorem imageProb (s : Set U) (e : Equiv.Perm U) : prob (e '' s) = prob s := by
  rw [prob,prob,ncard_image_of_injective _ e.injective]

def lift (x : Pair U) : Pair (U × U) := (x.1 ×ˢ univ, x.2 ×ˢ univ)

def fresh (x : Pair U) : Pair (U × U) := (univ ×ˢ x.1, univ ×ˢ x.2)

omit [Finite U] [Nonempty U] in
private theorem measure (x v : Pair U) (b : ℝ) :
    weight b (lift v ⊓ fresh x) =
      (1-b) * (prob v.1 * prob x.1) + b * (prob v.2 * prob x.2) := by
  have eq : lift v ⊓ fresh x = (v.1 ×ˢ x.1, v.2 ×ˢ x.2) := by
    ext <;> simp [lift,fresh]
  rw [eq]
  simp [weight,mul]

private def move (e : Equiv.Perm U) : Pair U ≃o Pair U where
  toFun v := (e '' v.1, e '' v.2)
  invFun v := (e.symm '' v.1, e.symm '' v.2)
  left_inv v := by simp [image_image]
  right_inv v := by simp [image_image]
  map_rel_iff' := and_congr (image_subset_image_iff e.injective) (image_subset_image_iff e.injective)

private theorem all_or_none (s x : Set U) (inv : ∀ e : Equiv.Perm U, e '' s = s) :
    prob (s ∩ x) = prob s * prob x := by
  classical
  rcases s.eq_empty_or_nonempty with rfl|⟨u,hu⟩
  · simp [zero]
  have all : s = univ := eq_univ_of_forall fun v =>
    (inv (Equiv.swap u v)) ▸ (show v ∈ Equiv.swap u v '' s from ⟨u,hu,by simp⟩)
  rw [all]
  simp [one]

def excess (b : ℝ) (x : Pair U) : ℝ :=
  b * (1-b) * (prob x.2 - prob x.1)^2

private theorem test {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (x : Pair U) :
    letI := ranking (U := U) b hb
    letI := ranking (U := U × U) b hb
    Trial lift x xᶜ (fresh x) 0 (excess b x) := by
  let := ranking (U := U) b hb
  let := ranking (U := U × U) b hb
  have w : (rk : Pair U → ℝ) = weight b := rfl
  have w' : (rk : Pair (U × U) → ℝ) = weight b := rfl
  have obs (v) :
      measured lift (fresh x) v =
        (1-b) * (prob v.1 * prob x.1) + b * (prob v.2 * prob x.2) :=
    measure ..
  constructor
  · rw [w]; change weight b (∅,∅) = _; simp [weight,zero]
  · rw [w']; change weight b (∅,∅) = _; simp [weight,zero]
  · rw [w]; change weight b (univ,univ) = _; simp [weight,one]
  · rw [w']; change weight b (univ,univ) = _; simp [weight,one]
  · intro u v; ext <;> simp [lift]
  · intro u v; ext <;> simp [lift]
  · intro v
    simp [w',w,lift,weight,mul,one]
  · exact sup_compl_eq_top
  · exact inf_compl_eq_bot
  · simp [w',w,weight,fresh,mul,one]
  · ext <;> simp [lift,fresh] <;> tauto
  · intro i invariant
    refine ⟨by rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq],?_⟩
    have fixed (e : Equiv.Perm U) : (e '' i.1, e '' i.2) = i := by
      let g := e.prodCongr (Equiv.refl U)
      have rect (s t : Set U) : g '' (s ×ˢ t) = (e '' s) ×ˢ t := by
        ext ⟨i,j⟩
        constructor
        · rintro ⟨⟨k,l⟩,⟨hk,hl⟩,eq⟩
          rw [← eq]
          exact ⟨⟨k,hk,rfl⟩,hl⟩
        · rintro ⟨⟨k,hk,eq⟩,hj⟩
          exact ⟨(k,j),⟨hk,hj⟩,Prod.ext eq rfl⟩
      apply invariant (move e) (move g)
      · intro v
        rw [w]
        change weight b (e '' v.1, e '' v.2) = _
        simp [weight,imageProb]
      · intro v
        rw [w']
        change weight b (g '' v.1, g '' v.2) = _
        simp [weight,imageProb]
      · intro v
        exact Prod.ext (rect _ _).symm (rect _ _).symm
      · have step (s) : g '' (univ ×ˢ s) = univ ×ˢ s := by
          rw [rect,image_univ_of_surjective e.surjective]
        exact Prod.ext (step _) (step _)
    rw [obs,w,add_zero]
    change _ ≤ (1-b)*prob (i.1 ∩ x.1) + b*prob (i.2 ∩ x.2)
    rw [all_or_none _ _ fun e => congrArg Prod.fst (fixed e),
      all_or_none _ _ fun e => congrArg Prod.snd (fixed e)]
  · rw [obs,w]
    unfold excess weight
    exact le_of_eq (by ring)

def hi : Pair U := (∅,univ)

/--
Finite examples with two conditional probabilities, attaining
the bound in the stability lemma. Take any two subsets of a common
nonempty finite type as the components of `x`; e.g., of cardinalities
1 and 3 for a four-element type. Here `b` is the probability of the
second layer.
-/
theorem attain (b : ℝ) (hb : b ∈ Ioo (0 : ℝ) 1) (x : Pair U)
    (h : prob x.1 < prob x.2) :
    letI := ranking (U := U) b hb
    letI := ranking (U := U × U) b hb
    Trial lift x xᶜ (fresh x) 0 (excess b x) ∧
    (letI := Ranked.metricSpace (Pair U); CompleteSpace (Pair U)) ∧
    0 < excess b x ∧
    rk (hi : Pair U) = b ∧
    measured lift (fresh x) hi - rk x * b =
      Real.sqrt (excess b x * b * (1-b)) := by
  let := ranking (U := U) b hb
  let := ranking (U := U × U) b hb
  have b₀ := hb.1
  have hb' : 0 < 1-b := by linarith only [hb.2]
  have hx := sub_pos.mpr h
  refine ⟨test hb x,?_,by unfold excess; positivity,?_,?_⟩
  · let := Ranked.metricSpace (Pair U)
    exact inferInstance
  · change weight b hi = _
    simp [hi,weight,zero,one]
  · change weight b (lift hi ⊓ fresh x) - weight b x * b = _
    rw [measure]
    simp only [hi,weight,zero,one]
    have e : excess b x * b * (1-b) = (b * (1-b) * (prob x.2 - prob x.1))^2 := by
      unfold excess; ring
    rw [e, Real.sqrt_sq (by positivity)]
    ring

end Sharp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Stability
