module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra.Legs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube.Score
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Index.Vector

/-!
# Mask phases and flags
-/

@[expose] public section

set_option autoImplicit false
noncomputable section


namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra

open Costume Index Pricing Tube Matrix LinearAlgebra.Langlands.MatrixTape LinearAlgebra.Langlands.MatrixTape
variable {I : Type}[Fintype I][DecidableEq I]
variable {L : Type}[NontriviallyNormedField L]

def tone (t : Mask I L) (i : I) : Shade :=
  if i = t.cold then 0 else if i = t.hot then 2 else 1

def tune (t : Mask I L) (sharp : Bool) (i : I) : ℝ :=
  if sharp then (if t.palette i then 0 else 1) else 1 / 2

section
variable {t : Mask I L} {w : I → ℕ} {x y : I → L} {sharp : Bool}
variable (h : t.Valid x y sharp w)
include h

lemma phase_ok (i) : Phase sharp (tone t i) (tune t sharp i) := by
  constructor
  · unfold tune; split_ifs <;> norm_num
  · unfold tune; split_ifs <;> norm_num
  · intro e
    have : i = t.cold := by unfold tone at e; split_ifs at e; assumption; all_goals contradiction
    subst i
    cases sharp <;> norm_num [tune, h.negative]
  · intro e
    have : i = t.hot := by
      by_contra n
      unfold tone at e
      rw [ite_eq_right n] at e
      split at e <;> contradiction
    subst i
    cases sharp <;> norm_num [tune, h.positive]

lemma separate_mask :
    ∃ V A : Change I L, t.full⁻¹ = V * A ∧ Safe V ∧
    Block (tune t sharp) V ∧ Block w A := by
  cases sharp
  · refine ⟨_, 1, (mul_one _).symm, h.safe.inv, ?_, Block.one⟩
    constructor <;> intro i j e <;> exact (e rfl).elim
  · obtain ⟨A, B, _, s, b, c, f⟩ := h.factor rfl
    rw [f, _root_.mul_inv_rev]
    have p (i j) (e : tune t true i ≠ tune t true j) : t.palette i ≠ t.palette j :=
       fun v => e (by simp [tune, v])
    exact ⟨_, _, rfl, s.inv, ⟨fun i j e => c.inv.front _ _ (p i j e),
      fun i j e => c.inv.rear _ _ (p i j e)⟩, b.inv⟩

variable {R : Type}[CommRing R](f : L →+* R)

omit h [Fintype I] in
private lemma solo_map {z : I → L} {k : I} (p : Solo z k) :
    ∃ a : R, IsUnit a ∧ f ∘ z = Pi.single k a := by
  have u : z k ≠ 0 := norm_ne_zero_iff.mp (by rw [p.1]; exact one_ne_zero)
  refine ⟨_, (isUnit_iff_ne_zero.mpr u).map f, funext fun i => ?_⟩
  by_cases e : i = k
  · simp [e]
  · simp [e, p.2 _ e]

private lemma sparse (U : Change I R)
    (p : U.val *ᵥ (f ∘ (t.full⁻¹.val *ᵥ x)) = f ∘ (t.full⁻¹.val *ᵥ x))
    (q : (f ∘ (y ᵥ* t.full.val)) ᵥ* U.val = f ∘ (y ᵥ* t.full.val))
    (i j) (e : ¬ tone t i ≤ tone t j) :
    U.val i j = 0 := by
  have ne : i ≠ j := by rintro rfl; exact e le_rfl
  by_cases c : j = t.cold
  · subst j
    obtain ⟨a, u, k⟩ := solo_map f h.hidden
    rw [k, mulVec_single] at p
    exact u.mul_left_eq_zero.mp ((congrFun p i).trans (Pi.single_eq_of_ne ne _))
  · have hot : i = t.hot := by
     by_contra g
     apply e
     unfold tone
     rw [ite_eq_right c, ite_eq_right g]
     split_ifs <;> decide
    subst i
    obtain ⟨a, u, k⟩ := solo_map f h.exposed
    rw [k, single_vecMul] at q
    exact u.mul_right_eq_zero.mp ((congrFun q j).trans (Pi.single_eq_of_ne ne.symm _))

private lemma triangular (M : Change I R)
    (p : M.val *ᵥ (f ∘ x) = f ∘ x) (q : (f ∘ y) ᵥ* M.val = f ∘ y) :
    let C := cross f t.full
  let U := C⁻¹ * M * C
  (∀ i j, ¬ tone t i ≤ tone t j → U.val i j = 0) ∧
  (∀ i j, ¬ tone t i ≤ tone t j → U⁻¹.val i j = 0) := by
  intro C U
  let a := f ∘ (t.full⁻¹.val *ᵥ x)
  let b := f ∘ (y ᵥ* t.full.val)
  have ua : U.val *ᵥ a = a := by
    rw [show a = C⁻¹.val *ᵥ (f ∘ x) from funext (f.map_mulVec _ _)]
    unfold U
    rw [mulVec_mulVec, Units.val_mul, Units.mul_inv_cancel_right, Units.val_mul,
      ← mulVec_mulVec, p]
  have ub : b ᵥ* U.val = b := by
    rw [show b = (f ∘ y) ᵥ* C.val from funext (f.map_vecMul _ _)]
    unfold U
    rw [vecMul_vecMul, Units.val_mul, ← _root_.mul_assoc, Units.val_mul,
      ← _root_.mul_assoc, C.mul_inv, _root_.one_mul, ← vecMul_vecMul, q]
  refine ⟨sparse h f U ua ub, sparse h f U⁻¹ ?_ ?_⟩
  · calc
     _ = U⁻¹.val *ᵥ (U.val *ᵥ a) := by rw [ua]
     _ = a := by rw [mulVec_mulVec, U.inv_mul, one_mulVec]
  · calc
     _ = b ᵥ* U.val ᵥ* U⁻¹.val := by rw [ub]
     _ = b := by rw [vecMul_vecMul, U.mul_inv, vecMul_one]

end

variable {ι : Type}[Fintype ι][DecidableEq ι]{d : ι → ℕ}

lemma factor {t : Mask (Shape d) L} {x y : ι → L} {sharp : Bool} {w : ∀ i, Fin (d i) → ℕ}
    (h : t.Valid (col x 1) (row y 1) sharp (rowWeight w))
    {R : Type}[CommRing R](f : L →+* R) (B : Loop d R) :
    ∃ (U : Change (Shape d) R) (V : Change (Shape d) L) (Z : Change (Shape d) R),
      cross f t.full⁻¹ * handU B = U * cross f V * Z ∧
      (∀ i j, ¬tone t i ≤ tone t j → U.val i j = 0) ∧
      (∀ i j, ¬tone t i ≤ tone t j → U⁻¹.val i j = 0) ∧
      Safe V ∧ Block (tune t sharp) V ∧ Block (rowWeight w) Z := by
  have a : f ∘ (col x 1 : Shape d → L) = col (f ∘ x) 1 := by
     funext ⟨i, k, l⟩
     by_cases e : k = l <;> simp [e]
  have b : f ∘ (row y 1 : Shape d → L) = row (f ∘ y) 1 := by
     funext ⟨i, k, l⟩
     by_cases e : l = k <;> simp [e]
  obtain ⟨p, q⟩ := triangular h f (duet B) (by rw [a, duet_col]) (by rw [b, duet_row])
  obtain ⟨V, A, e, s, v, r⟩ := separate_mask h
  refine ⟨_, V, cross f A * footU B, ?_, p, q, s, v, Block.mul ?_ (foot_block B w)⟩
  · rw [_root_.mul_assoc _ (cross f V), ← _root_.mul_assoc (cross f V),
       ← cross_mul, ← e, cross_inv]
    simp [duet, _root_.mul_assoc]
  · constructor <;> intro i j g
    · rw [cross_val, map_apply, r.front _ _ g, map_zero]
    · rw [cross_inv_val, map_apply, r.rear _ _ g, map_zero]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra
