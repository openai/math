module

public import OAI.NumberTheory.Langlands.ArchOps
import OAI.NumberTheory.Langlands.ParamRoots

/-!
# Weights of archimedean parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open ArchBlock LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] (σ : K →+* ℂ)
  (P Q : Param (LocalWeil K))

open Classical in
/-- Inclusion of the complex multiplicative group for the orientation σ. (For real K this is
the standard inclusion for any continuous σ.) -/
def complexIn : ℂˣ →ₜ* LocalWeil K :=
  if σ = archEmb K then ofComplex K else (ofComplex K).comp starHom

variable (K) in
@[simp] theorem complexIn_archEmb : complexIn (archEmb K) = ofComplex K :=
  ite_eq_left rfl

theorem complexIn_of_ne (h : σ ≠ archEmb K) :
    complexIn σ = (ofComplex K).comp starHom :=
  ite_eq_right h

theorem weights_of_ne (h : σ ≠ archEmb K) :
    P.weights σ = (P.weights (archEmb K)).map flipWeight := by
  rw [weights_archEmb, weights, ite_eq_right h]
  rfl

@[simp] theorem weights_zero : (0 : Param (LocalWeil K)).weights σ = 0 := by simp [weights]

@[simp] theorem weights_add : (P + Q).weights σ = P.weights σ + Q.weights σ := by
  simp only [weights, archBlocks_add]
  split <;> simp

/-- The additive map for `weights`. -/
def weightsHom : Param (LocalWeil K) →+ Multiset (ℤ × ℂ) where
  toFun x := x.weights σ
  map_zero' := weights_zero ..
  map_add' _ _ := weights_add ..

@[simp] theorem weightsHom_apply (x : Param (LocalWeil K)) : (weightsHom σ) x = x.weights σ := rfl

@[simp] theorem weights_sum {ι : Type*} (s : Finset ι) (p : ι → Param (LocalWeil K)) :
    (∑ i ∈ s, p i).weights σ = ∑ i ∈ s, (p i).weights σ :=
  map_sum (weightsHom σ) p s

@[simp] theorem weights_multiset_sum (s : Multiset (Param (LocalWeil K))) :
    s.sum.weights σ = (s.map (·.weights σ)).sum :=
  map_multiset_sum (weightsHom σ) s

@[simp] theorem weights_nsmul (n : ℕ) (x : Param (LocalWeil K)) :
    (n • x).weights σ = n • x.weights σ :=
  map_nsmul (weightsHom σ) n x

theorem weights_param_archEmb {b : ArchBlock} (hd : b.degree = absDegree K) :
    (b.param K).weights (archEmb K) = b.weights := by
  simp [weights_archEmb, archBlocks_param hd]

theorem comp_ofComplex :
    P.comp (ofComplex K) = ((P.weights (archEmb K)).map weightParam).sum := by
  induction P using arch_induction with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | block b hd => rw [weights_param_archEmb hd, comp_param hd]

theorem comp_complexIn : P.comp (complexIn σ) = ((P.weights σ).map weightParam).sum := by
  by_cases h : σ = archEmb K
  · rw [h, complexIn_archEmb, comp_ofComplex]
  rw [weights_of_ne σ P h, complexIn_of_ne σ h]
  change (P.comp (ofComplex K)).comp starHom = _
  rw [comp_ofComplex]
  simp [comp_weightParam_star]

theorem weights_eq_iff (m : Multiset (ℤ × ℂ)) :
    P.weights σ = m ↔ P.comp (complexIn σ) = (m.map weightParam).sum := by
  rw [comp_complexIn]
  exact weightParam_sum_injective.eq_iff.symm

theorem weights_eq_iff_char (m : Multiset (ℤ × ℂ)) :
    P.weights σ = m ↔ ∀ z, P.char (complexIn σ z) = (m.map (weightChar · z)).sum := by
  rw [weights_eq_iff, Param.ext_iff, funext_iff]
  simp only [char_sum_weightParam]
  rfl

theorem char_complexIn (z) :
    P.char (complexIn σ z) = ((P.weights σ).map (weightChar · z)).sum :=
  (weights_eq_iff_char ..).mp rfl z

@[simp] theorem card_weights : (P.weights σ).card = P.dim := by
  rw [← dim_comp P (complexIn σ), comp_complexIn]
  simp

theorem factors_comp_complexIn :
    (P.comp (complexIn σ)).factors = (P.weights σ).map weightParam := by
  rw [comp_complexIn, factors_weightParam_sum]

theorem mem_weights (a) : a ∈ P.weights σ ↔ weightParam a ≤ P.comp (complexIn σ) := by
  rw [← (simple_weightParam a).mem_factors, factors_comp_complexIn,
    Multiset.mem_map_of_injective weightParam_injective]

@[simp] theorem roots_weightParam (a) (z) :
    (weightParam a).roots z = {weightChar a z} := by
  rw [← char_weightParam, eq_lineUnit_of_dim_eq_one (dim_weightParam a),
    roots_lineUnit, char_lineUnit]

theorem roots_complexIn (z) :
    P.roots (complexIn σ z) = (P.weights σ).map (weightChar · z) := by
  rw [← roots_comp, comp_complexIn]
  induction P.weights σ using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, roots_add, roots_weightParam, ih,
      Multiset.map_cons, Multiset.singleton_add]

theorem roots_ofComplex (z) :
    P.roots (ofComplex K z) = (P.weights (archEmb K)).map (weightChar · z) := by
  rw [← complexIn_archEmb, roots_complexIn]

@[simp] theorem weights_one : (1 : Param (LocalWeil K)).weights σ = {0} := by
  simp [weights_eq_iff]

theorem weights_mul :
    (P * Q).weights σ = (P.weights σ).bind (fun a => (Q.weights σ).map (a + ·)) := by
  rw [weights_eq_iff, comp_mul, comp_complexIn, comp_complexIn]
  have h (a) (m : Multiset (ℤ × ℂ)) :
      weightParam a * (m.map weightParam).sum = ((m.map (a + ·)).map weightParam).sum := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons _ _ ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, ih, weightParam_add]
  induction P.weights σ using Multiset.induction_on with
  | empty => simp
  | cons a _ ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_mul, ih, h, Multiset.cons_bind,
      Multiset.map_add, Multiset.sum_add]

@[simp] theorem weights_dual :
    P.dual.weights σ = (P.weights σ).map (- ·) := by
  rw [weights_eq_iff, ← dual_comp, comp_complexIn]
  simp

@[simp] theorem weights_twist (s : ℂ) :
    (P.twist s).weights σ = (P.weights σ).map (· + (0, s)) := by
  simp only [weights, archBlocks_twist]
  split <;> simp [Multiset.map_bind, Multiset.bind_map]

theorem weights_conj_archEmb :
    P.weights ((starRingEnd ℂ).comp (archEmb K)) = (P.weights (archEmb K)).map flipWeight := by
  by_cases h : (starRingEnd ℂ).comp (archEmb K) = archEmb K
  · rw [h]
    rcases absDegree_arch K with hr | hc
    · induction P using arch_induction with
      | zero => simp
      | add _ _ h₁ h₂ => simp only [weights_add, Multiset.map_add, ← h₁, ← h₂]
      | block b hd =>
        rw [weights_param_archEmb hd, ← weights_mirror, mirror_eq b (hd.trans hr)]
    · obtain ⟨x, hx⟩ := surjective_archEmb hc Complex.I
      have hi := congrArg Complex.im (DFunLike.congr_fun h x)
      norm_num [hx] at hi
  · exact weights_of_ne _ _ h

theorem weights_conj (h : Continuous σ) :
    P.weights ((starRingEnd ℂ).comp σ) = (P.weights σ).map flipWeight := by
  rcases eq_archEmb_or_conj σ h with rfl | rfl
  · exact weights_conj_archEmb _
  · have e : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp (archEmb K)) = archEmb K :=
      RingHom.ext (by simp)
    rw [e, weights_conj_archEmb]
    simp

end OAI.NumberTheory.Langlands.Param
