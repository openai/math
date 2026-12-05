module

public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Monopole.SpinSD
public import OAI.Yamabe.Manifolds.Alternating.Forms

namespace OAI

/-! Self-dual and anti-self-dual coordinates of two-forms. -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace Yamabe.Monopole.DualityComponents
open Manifolds
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E]

local notation "e" => E4.basis

section Components
variable [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

def coeffTwo (a b : Fin 4) : Alternating E4 E 2 →L[ℝ] E :=
  ContinuousAlternatingMap.apply ℝ _ _ ![e a, e b]

def electric : Alternating E4 E 2 →L[ℝ] DualityComponents E :=
  piL ![coeffTwo 0 1, coeffTwo 0 2, coeffTwo 0 3]

lemma electric_apply (ω : Alternating E4 E 2) :
    electric ω = mk (ω ![e 0, e 1]) (ω ![e 0, e 2]) (ω ![e 0, e 3]) := by
  ext i; fin_cases i <;> rfl

def magnetic : Alternating E4 E 2 →L[ℝ] DualityComponents E :=
  piL ![coeffTwo 2 3, -coeffTwo 1 3, coeffTwo 1 2]

lemma magnetic_apply (ω : Alternating E4 E 2) :
    magnetic ω = mk (ω ![e 2, e 3]) (-ω ![e 1, e 3]) (ω ![e 1, e 2]) := by
  ext i; fin_cases i <;> rfl

/-- Plus component, with sum (not average) normalization. -/
def plus : Alternating E4 E 2 →L[ℝ] DualityComponents E := electric + magnetic

lemma plus_def (ω : Alternating E4 E 2) : plus ω = electric ω + magnetic ω := rfl

lemma plus_apply (ω : Alternating E4 E 2) :
    plus ω = mk
      (ω ![e 0,e 1] + ω ![e 2,e 3])
      (ω ![e 0,e 2] - ω ![e 1,e 3])
      (ω ![e 0,e 3] + ω ![e 1,e 2]) := by
  rw [plus_def, electric_apply, magnetic_apply]
  ext i; fin_cases i <;> simp [sub_eq_add_neg]

lemma plus_map (T : E →L[ℝ] F) (ω : Alternating E4 E 2) :
    plus (Alternating.map T ω) = mapL T (plus ω) := by
  ext i; fin_cases i <;> simp [plus_apply, Alternating.map]

/-- Minus component, with sum (not average) normalization. -/
def minus : Alternating E4 E 2 →L[ℝ] DualityComponents E := electric - magnetic

lemma minus_def (ω : Alternating E4 E 2) : minus ω = electric ω - magnetic ω := rfl

lemma minus_apply (ω : Alternating E4 E 2) :
    minus ω = mk
      (ω ![e 0,e 1] - ω ![e 2,e 3])
      (ω ![e 0,e 2] + ω ![e 1,e 3])
      (ω ![e 0,e 3] - ω ![e 1,e 2]) := by
  rw [minus_def, electric_apply, magnetic_apply]
  ext i; fin_cases i <;> simp [sub_eq_add_neg]

lemma minus_map (T : E →L[ℝ] F) (ω : Alternating E4 E 2) :
    minus (Alternating.map T ω) = mapL T (minus ω) := by
  ext i; fin_cases i <;> simp [minus_apply, Alternating.map]

lemma alt_flip (ω : Alternating E4 E 2) (x y : E4) :
    ω ![x,y] = -ω ![y,x] := by
  have : ![x,y] = ![y,x] ∘ Equiv.swap 0 1 := by funext i; fin_cases i <;> simp
  rw [this]; exact ω.toAlternatingMap.map_swap _ (by decide)

lemma alt_ext_basis {ω η : Alternating E4 E 2}
    (h : ∀ i j, i < j → ω ![e i,e j] = η ![e i,e j]) : ω = η := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply E4.basis.toBasis.ext_alternating
  intro v hv
  have : (fun i => E4.basis.toBasis (v i)) = ![e (v 0), e (v 1)] := by
    simp; funext i; fin_cases i <;> rfl
  rw [this]
  change ω _ = η _
  rcases (hv.ne (by decide : (0:Fin 2) ≠ 1)).lt_or_gt with h'|h'
  · exact h _ _ h'
  · rw [alt_flip, alt_flip η, h _ _ h']

lemma alt_ext_components {ω η : Alternating E4 E 2}
    (he : electric ω = electric η) (hm : magnetic ω = magnetic η) : ω = η := by
  apply alt_ext_basis
  intro i j hij
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact congrArg (· 0) he
  · exact congrArg (· 1) he
  · exact congrArg (· 2) he
  · exact congrArg (· 2) hm
  · exact neg_injective (congrArg (· 1) hm)
  · exact congrArg (· 0) hm

local notation "half" => (1/2 : ℝ)

lemma electric_eq (ω : Alternating E4 E 2) :
    electric ω = half • (plus ω + minus ω) := by rw [plus_def, minus_def]; module

lemma magnetic_eq (ω : Alternating E4 E 2) :
    magnetic ω = half • (plus ω - minus ω) := by rw [plus_def, minus_def]; module

lemma alt_ext {ω η : Alternating E4 E 2}
    (hp : plus ω = plus η) (hm : minus ω = minus η) : ω = η := by
  apply alt_ext_components
  · rw [electric_eq, electric_eq η, hp, hm]
  · rw [magnetic_eq, magnetic_eq η, hp, hm]

/-! ### Reconstruction -/

/-- Coordinate area form. -/
def area (i j : Fin 4) : Alternating E4 ℝ 2 where
  toFun v := E4.proj i (v 0) * E4.proj j (v 1) - E4.proj i (v 1) * E4.proj j (v 0)
  cont := by fun_prop
  map_update_add' := by
    intro _ v k x y
    fin_cases k <;> simp <;> ring
  map_update_smul' := by
    intro _ v k r x
    fin_cases k <;> simp <;> ring
  map_eq_zero_of_eq' := by
    intro v k l h hne
    fin_cases k <;> fin_cases l <;> first | contradiction | simp_all

lemma area_apply (i j : Fin 4) (v : Fin 2 → E4) :
    area i j v = v 0 i * v 1 j - v 1 i * v 0 j := rfl

def packThree (a b c : Alternating E4 ℝ 2) : Alternating E4 (DualityComponents ℝ) 2 :=
  Alternating.map (single 0) a + Alternating.map (single 1) b + Alternating.map (single 2) c

lemma packThree_apply (a b c : Alternating E4 ℝ 2) (v : Fin 2 → E4) :
    packThree a b c v = mk (a v) (b v) (c v) := by
  ext i; fin_cases i <;> simp [packThree, Alternating.map]

def fieldE : Alternating E4 (DualityComponents ℝ) 2 := packThree (area 0 1) (area 0 2) (area 0 3)
def fieldM : Alternating E4 (DualityComponents ℝ) 2 := packThree (area 2 3) (-area 1 3) (area 1 2)

/-- Self-dual basis forms: 01+23 etc. -/
def fieldPlus := fieldE + fieldM
/-- Anti-self-dual basis forms: 01−23 etc. -/
def fieldMinus := fieldE - fieldM

def unitVec (i : Fin 3) : DualityComponents ℝ := single i 1
@[simp] lemma unitVec_apply (i j : Fin 3) :
    unitVec i j = if j = i then 1 else 0 := single_apply ..

lemma electric_fieldE : electric fieldE = ofFun unitVec := by
  simp [electric_apply, fieldE, packThree_apply, area_apply]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma magnetic_fieldE : magnetic fieldE = 0 := by
  simp [magnetic_apply, fieldE, packThree_apply, area_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma electric_fieldM : electric fieldM = 0 := by
  simp [electric_apply, fieldM, packThree_apply, area_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma magnetic_fieldM : magnetic fieldM = ofFun unitVec := by
  simp [magnetic_apply, fieldM, packThree_apply, area_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma plus_fieldPlus : plus fieldPlus = (2:ℝ) • ofFun unitVec := by
  simp [plus_def, fieldPlus, electric_fieldE, electric_fieldM,
    magnetic_fieldE, magnetic_fieldM, two_smul]

lemma minus_fieldPlus : minus fieldPlus = 0 := by
  simp [minus_def, fieldPlus, electric_fieldE, electric_fieldM, magnetic_fieldE, magnetic_fieldM]

lemma minus_fieldMinus : minus fieldMinus = (2:ℝ) • ofFun unitVec := by
  simp [minus_def, fieldMinus, electric_fieldE, electric_fieldM,
    magnetic_fieldE, magnetic_fieldM, two_smul]

lemma plus_fieldMinus : plus fieldMinus = 0 := by
  simp [plus_def, fieldMinus, electric_fieldE, electric_fieldM, magnetic_fieldE, magnetic_fieldM]

/-- Dot with self-dual components ℝ. -/
def dot : DualityComponents E →L[ℝ] DualityComponents ℝ →L[ℝ] E :=
  (LinearMap.toContinuousLinearMap (E:=DualityComponents ℝ) (𝕜:=ℝ) (F':=DualityComponents E →L[ℝ] E) {
    toFun t := ∑ i, t i • proj i
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [smul_smul, Finset.smul_sum]
  }).flip

lemma dot_apply (x : DualityComponents E) (t : DualityComponents ℝ) :
    dot x t = ∑ i, t i • x i := by
  change (∑ i, t i • proj i) x = _
  simp

@[simp] lemma dot_unitVec (x : DualityComponents E) (i : Fin 3) : dot x (unitVec i) = x i := by
  simp [dot_apply]

/-- Plus inclusion, right inverse to projection. -/
def ofPlus : DualityComponents E →L[ℝ] Alternating E4 E 2 :=
  half • (Alternating.mapL.flip fieldPlus).comp dot

lemma ofPlus_def (x : DualityComponents E) :
    ofPlus x = half • Alternating.map (dot x) fieldPlus := rfl

lemma ofPlus_apply (x : DualityComponents E) (v : Fin 2 → E4) :
    ofPlus x v = half • dot x (fieldPlus v) := rfl

@[simp] lemma plus_ofPlus (x : DualityComponents E) : plus (ofPlus x) = x := by
  rw [ofPlus_def, map_smul, plus_map, plus_fieldPlus, map_smul, smul_smul]
  norm_num
  ext; simp

@[simp] lemma minus_ofPlus (x : DualityComponents E) : minus (ofPlus x) = 0 := by
  simp [ofPlus_def, minus_map, minus_fieldPlus]

lemma map_ofPlus (T : E →L[ℝ] F) (x : DualityComponents E) :
    Alternating.map T (ofPlus x) = ofPlus (mapL T x) := by
  apply alt_ext
  · simp [plus_map]
  · simp [minus_map]

/-- Minus inclusion, right inverse to projection. -/
def ofMinus : DualityComponents E →L[ℝ] Alternating E4 E 2 :=
  half • (Alternating.mapL.flip fieldMinus).comp dot

lemma ofMinus_def (x : DualityComponents E) :
    ofMinus x = half • Alternating.map (dot x) fieldMinus := rfl

lemma ofMinus_apply (x : DualityComponents E) (v : Fin 2 → E4) :
    ofMinus x v = half • dot x (fieldMinus v) := rfl

@[simp] lemma minus_ofMinus (x : DualityComponents E) : minus (ofMinus x) = x := by
  rw [ofMinus_def, map_smul, minus_map, minus_fieldMinus, map_smul, smul_smul]
  norm_num
  ext; simp

@[simp] lemma plus_ofMinus (x : DualityComponents E) : plus (ofMinus x) = 0 := by
  simp [ofMinus_def, plus_map, plus_fieldMinus]

lemma map_ofMinus (T : E →L[ℝ] F) (x : DualityComponents E) :
    Alternating.map T (ofMinus x) = ofMinus (mapL T x) := by
  apply alt_ext
  · simp [plus_map]
  · simp [minus_map]

@[simp] lemma ofPlus_add_ofMinus (ω : Alternating E4 E 2) :
    ofPlus (plus ω) + ofMinus (minus ω) = ω := by
  apply alt_ext <;> simp

end Components

/-! ### Pointwise densities -/

variable [InnerProductSpace ℝ E]

lemma inner_plus_sub_minus (ω η : Alternating E4 E 2) :
    ⟪plus ω, plus η⟫ - ⟪minus ω, minus η⟫ =
    2 * (⟪electric ω, magnetic η⟫ + ⟪magnetic ω, electric η⟫) := by
  rw [plus_def, plus_def η, minus_def, minus_def η]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  ring

lemma plus_sq_sub_minus_sq (ω : Alternating E4 E 2) :
    ‖plus ω‖^2 - ‖minus ω‖^2 =
    4 * (⟪ω ![e 0,e 1], ω ![e 2,e 3]⟫
       - ⟪ω ![e 0,e 2], ω ![e 1,e 3]⟫
       + ⟪ω ![e 0,e 3], ω ![e 1,e 2]⟫) := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_plus_sub_minus,
    real_inner_comm (electric ω), electric_apply, magnetic_apply, inner_eq_sum]
  simp [Fin.sum_univ_three]
  ring

private lemma four (f : Fin 4 → Fin 4 → ℝ) (diag : ∀ i, f i i = 0)
    (sym : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = 2 * (f 0 1 + f 0 2 + f 0 3 + (f 2 3 + f 1 3 + f 1 2)) := by
  simp only [Fin.sum_univ_four, diag]
  rw [sym 1 0, sym 2 0, sym 2 1, sym 3 0, sym 3 1, sym 3 2]
  ring

lemma inner_plus_add_minus (ω η : Alternating E4 E 2) :
    ⟪plus ω, plus η⟫ + ⟪minus ω, minus η⟫ =
    ∑ i, ∑ j, ⟪ω ![e i,e j], η ![e i,e j]⟫ := by
  calc
    _ = 2 * (⟪electric ω, electric η⟫ + ⟪magnetic ω, magnetic η⟫) := by
      rw [plus_def, plus_def η, minus_def, minus_def η]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      ring
    _ = _ := by
      rw [four]
      · simp [electric_apply, magnetic_apply, inner_eq_sum, Fin.sum_univ_three]
      · intro i
        have : ω ![e i,e i] = 0 := ω.map_eq_zero_of_eq' _ 0 1 rfl (by decide)
        rw [this, inner_zero_left]
      · intro i j
        rw [alt_flip, alt_flip η, inner_neg_neg]

lemma plus_sq_add_minus_sq (ω : Alternating E4 E 2) :
    ‖plus ω‖^2 + ‖minus ω‖^2 =
    ∑ i, ∑ j, ‖ω ![e i,e j]‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using inner_plus_add_minus ω ω

end Yamabe.Monopole.DualityComponents

end

end OAI
