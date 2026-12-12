module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.Radix
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Digits
public import OAI.Analysis.QuasiAdditivePi
public import OAI.NumberTheory.ModularRescaling

/-!
# Approximate actions of modular matrices

Transfer the action of a matrix over the auxiliary radix to binary labels by rounded
rescaling. The action reverses the direction of the matrix and is additive and
functorial modulo errors of negligible normalized logarithmic size.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory (rescaleZMod rescaleZMod_carry rescaleZMod_mul_error)

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter Topology

variable {ι : Type}

/-- Macroscopic regime. Weight tends to zero, scaled bit-width has a
real limit. -/
structure CompatibleRadixScale (s : Scale ι) (b : ι → ℕ) : Prop where
  null : Tendsto s.weight s.U (𝓝 0)
  lim : ∃ t : ℝ, Tendsto (fun i ↦ s.weight i * b i) s.U (𝓝 t)

section

variable {s : Scale ι}

lemma eval_const (h : Tendsto s.weight s.U (𝓝 0)) (c : ℝ) :
    s.eval (fun _ ↦ c) = 0 :=
  (s.eval_eq_zero_iff).mpr (by simpa using h.mul_const c)

lemma thin_of_codes (h : Tendsto s.weight s.U (𝓝 0)) {X Y : ι → Type} {A : Type}
    {f : ∀ i, X i → Y i} (c : Finset A) (decode : ∀ i, A → Y i)
    (H : ∀ i x, ∃ a ∈ c, decode i a = f i x) :
    s.Thin f := by
  apply Scale.Thin.of_encard_bound (fun _ ↦ c.card) (eval_const h _).le
  refine .of_forall fun i ↦ ?_
  have hsub : Set.range (f i) ⊆ decode i '' (c : Set A) := by
    rintro _ ⟨x, rfl⟩; exact H i x
  simpa using (Set.encard_le_encard hsub).trans (Set.encard_image_le _ _)

end

section

variable {s : Scale ι} (h : Tendsto s.weight s.U (𝓝 0))
  (n m : ι → ℕ) [∀ i, NeZero (n i)]

include h

lemma quasi_rescaleZMod :
    s.QuasiAdditive (fun i (x : ZMod (n i)) ↦ rescaleZMod (m i) x) := by
  apply thin_of_codes h (Finset.Icc (0 : ℤ) 1) (fun _ ↦ Int.cast)
  exact fun _ _ ↦ rescaleZMod_carry ..

lemma near_rescaleZMod_rescaleZMod [∀ i, NeZero (m i)]
    (A : ℕ) (hA : ∀ i, n i ≤ A * m i) :
    s.Near (fun i (x : ZMod (n i)) ↦ rescaleZMod (n i) (rescaleZMod (m i) x))
      (fun _ x ↦ x) := by
  apply thin_of_codes h (Finset.Icc (-(1 + (A : ℤ))) (1 + A)) (fun _ ↦ Int.cast)
  intro i x
  obtain ⟨d, hd, e⟩ := rescaleZMod_mul_error (m i) 1 x
  refine ⟨d, Finset.mem_Icc.mpr (abs_le.mp ?_), by simpa using e⟩
  have hm := Nat.pos_of_ne_zero (NeZero.ne (m i))
  have : (n i : ℝ) / m i ≤ A := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hA i
  simp only [Int.cast_one, abs_one, mul_one] at hd
  exact_mod_cast hd.trans (by gcongr : _ ≤ 1 + (A : ℝ))

end

/-! ## Physical versus auxiliary -/

variable {L : ℕ} {I J H : Type}

section

variable {b : ℕ}

/-- Binary → auxiliary. -/
def toPrimePowerLabels (L : ℕ) (x : ComplexDigits b I) : Label L b I :=
  fun i ↦ (rescaleZMod _ (x i).1, rescaleZMod _ (x i).2)

/-- Auxiliary → binary. -/
def toBinaryLabels (x : Label L b I) : ComplexDigits b I :=
  fun i ↦ (rescaleZMod _ (x i).1, rescaleZMod _ (x i).2)

@[simp] lemma toPrimePowerLabels_zero : toPrimePowerLabels L (0 : ComplexDigits b I) = 0 := by
  ext <;> simp [toPrimePowerLabels]

@[simp] lemma toBinaryLabels_zero : toBinaryLabels (0 : Label L b I) = 0 := by
  ext <;> simp [toBinaryLabels]

variable [Fintype J]

/-- Label pullback along a wire matrix. -/
def labelMap (M : Matrix J I (R L b)) : Label L b J →+ Label L b I where
  toFun x i := ((Mᵀ *ᵥ (fun j ↦ (x j).1)) i, (Mᵀ *ᵥ (fun j ↦ (x j).2)) i)
  map_zero' := by ext <;> exact congrFun (mulVec_zero _) _
  map_add' _ _ := by ext <;> exact congrFun (mulVec_add _ _ _) _

lemma labelMap_fst (M : Matrix J I (R L b)) (x : Label L b J) (i : I) :
    (labelMap M x i).1 = (Mᵀ *ᵥ (fun j ↦ (x j).1)) i := rfl

lemma labelMap_snd (M : Matrix J I (R L b)) (x : Label L b J) (i : I) :
    (labelMap M x i).2 = (Mᵀ *ᵥ (fun j ↦ (x j).2)) i := rfl

lemma labelMap_apply (M : Matrix J I (R L b)) (x : Label L b J) (i : I) :
    labelMap M x i = ∑ j, M j i • x j := by
  ext
  · rw [Prod.fst_sum]; rfl
  · rw [Prod.snd_sum]; rfl

lemma labelMap_mul [Fintype H] (M : Matrix H J (R L b)) (N : Matrix J I (R L b))
    (x : Label L b H) :
    labelMap (M * N) x = labelMap N (labelMap M x) := by
  ext <;> simp [labelMap_fst, labelMap_snd, transpose_mul, mulVec_mulVec]

lemma labelMap_add (M N : Matrix J I (R L b)) (x : Label L b J) :
    labelMap (M + N) x = labelMap M x + labelMap N x := by
  ext <;> simp [labelMap_fst, labelMap_snd, add_mulVec]

lemma labelMap_neg (M : Matrix J I (R L b)) (x : Label L b J) :
    labelMap (-M) x = -(labelMap M x) := by
  ext <;> simp [labelMap_fst, labelMap_snd, neg_mulVec]

lemma labelMap_zero (x : Label L b J) :
    labelMap (0 : Matrix J I _) x = 0 := by
  ext <;> simp [labelMap_fst, labelMap_snd]

lemma labelMap_one [DecidableEq J] (x : Label L b J) :
    labelMap (1 : Matrix J J _) x = x := by
  ext <;> simp [labelMap_fst, labelMap_snd]

/-- Virtual label map on physical buses, contravariant in the wire
matrix. -/
def approximateAction (M : Matrix J I (R L b)) (x : ComplexDigits b J) : ComplexDigits b I :=
  toBinaryLabels (labelMap M (toPrimePowerLabels L x))

lemma approximateAction_apply (M : Matrix J I (R L b)) (x : ComplexDigits b J) :
    approximateAction M x = toBinaryLabels (labelMap M (toPrimePowerLabels L x)) := rfl

@[simp] lemma approximateAction_zero (x : ComplexDigits b J) : approximateAction (0 : Matrix J I (R L b)) x = 0 := by
  rw [approximateAction_apply, labelMap_zero, toBinaryLabels_zero]

@[simp] lemma approximateAction_apply_zero (M : Matrix J I (R L b)) : approximateAction M 0 = 0 := by
  rw [approximateAction_apply, toPrimePowerLabels_zero, map_zero, toBinaryLabels_zero]

end

/-! ## Macroscopic behavior -/

variable {s : Scale ι} {b : ι → ℕ}

lemma quasi_labelMap [Fintype J] (M : ∀ i, Matrix J I (R L (b i))) :
    s.QuasiAdditive (fun i x ↦ labelMap (M i) x) :=
  .of_additive fun _ _ _ ↦ map_add ..

section

variable (I : Type) [Finite I] {X Y : ι → Type} [∀ i, AddCommGroup (Y i)]
  {f g : ∀ i, X i → Y i}

lemma near_double (h : s.Near f g) :
    s.Near
      (fun i (x : I → X i × X i) j ↦ (f i (x j).1, f i (x j).2))
      (fun i x j ↦ (g i (x j).1, g i (x j).2)) :=
  Scale.Near.pi fun j ↦
    (h.comp_right (fun i (x : I → X i × X i) ↦ (x j).1)).pair
      (h.comp_right (fun i (x : I → X i × X i) ↦ (x j).2))

lemma quasi_double [∀ i, AddCommGroup (X i)] (h : s.QuasiAdditive f) :
    s.QuasiAdditive (fun i (x : I → X i × X i) j ↦ (f i (x j).1, f i (x j).2)) :=
  Scale.QuasiAdditive.pi fun j ↦
    have h₁ : s.QuasiAdditive (fun i (x : I → X i × X i) ↦ (x j).1) :=
      .of_additive fun _ _ _ ↦ rfl
    have h₂ : s.QuasiAdditive (fun i (x : I → X i × X i) ↦ (x j).2) :=
      .of_additive fun _ _ _ ↦ rfl
    (h.comp h₁).pair (h.comp h₂)

end

namespace CompatibleRadixScale

variable (w : CompatibleRadixScale s b)
include w

section

variable (L I) [Finite I]

lemma quasi_toPrimePowerLabels :
    s.QuasiAdditive (fun i (x : ComplexDigits (b i) I) ↦ toPrimePowerLabels L x) := by
  exact quasi_double I (quasi_rescaleZMod w.null (fun i ↦ 2 ^ b i) (fun i ↦ L ^ depth L (b i)))

variable [Fact L.Prime]

lemma quasi_toBinaryLabels :
    s.QuasiAdditive (fun i (x : Label L (b i) I) ↦ toBinaryLabels x) :=
  quasi_double I (quasi_rescaleZMod w.null (fun i ↦ L ^ depth L (b i)) (fun i ↦ 2 ^ b i))

lemma near_toBinaryLabels_toPrimePowerLabels :
    s.Near (fun i (x : ComplexDigits (b i) I) ↦ toBinaryLabels (toPrimePowerLabels L x)) (fun _ x ↦ x) :=
  near_double I (near_rescaleZMod_rescaleZMod w.null (fun i ↦ 2 ^ b i) (fun i ↦ L ^ depth L (b i))
    L (fun _ ↦ (lt_pow_depth_mul L _).le.trans (mul_comm _ _).le))

lemma near_toPrimePowerLabels_toBinaryLabels :
    s.Near (fun i (x : Label L (b i) I) ↦ toPrimePowerLabels L (toBinaryLabels x)) (fun _ x ↦ x) :=
  near_double I (near_rescaleZMod_rescaleZMod w.null (fun i ↦ L ^ depth L (b i)) (fun i ↦ 2 ^ b i)
    1 (fun _ ↦ (pow_depth_le _ _).trans (one_mul _).ge))

end

variable [Fact L.Prime] [Fintype J]

lemma quasi_approximateAction [Finite I] (M : ∀ i, Matrix J I (R L (b i))) :
    s.QuasiAdditive (fun i ↦ approximateAction (M i)) :=
  (w.quasi_toBinaryLabels L I).comp ((quasi_labelMap M).comp (w.quasi_toPrimePowerLabels L J))

variable (L J) in
lemma approximateAction_one [DecidableEq J] :
    s.Near (fun i ↦ approximateAction (1 : Matrix J J (R L (b i)))) (fun _ x ↦ x) := by
  unfold approximateAction
  simp only [labelMap_one]
  exact w.near_toBinaryLabels_toPrimePowerLabels L J

variable [Finite I]

lemma approximateAction_mul [Fintype H]
    (M : ∀ i, Matrix H J (R L (b i))) (N : ∀ i, Matrix J I (R L (b i))) :
    s.Near (fun i ↦ approximateAction (M i * N i)) (fun i x ↦ approximateAction (N i) (approximateAction (M i) x)) := by
  unfold approximateAction
  simp only [labelMap_mul]
  exact (w.quasi_toBinaryLabels L I).map_near ((quasi_labelMap N).map_near
    ((w.near_toPrimePowerLabels_toBinaryLabels L J).symm.comp_right (fun i x ↦ labelMap (M i) (toPrimePowerLabels L x))))

lemma approximateAction_add (M N : ∀ i, Matrix J I (R L (b i))) :
    s.Near (fun i ↦ approximateAction (M i + N i)) (fun i x ↦ approximateAction (M i) x + approximateAction (N i) x) := by
  unfold approximateAction
  simp only [labelMap_add]
  exact (w.quasi_toBinaryLabels L I).map_add
    (fun i x ↦ labelMap (M i) (toPrimePowerLabels L x)) (fun i x ↦ labelMap (N i) (toPrimePowerLabels L x))

lemma approximateAction_neg (M : ∀ i, Matrix J I (R L (b i))) :
    s.Near (fun i ↦ approximateAction (-M i)) (fun i x ↦ -approximateAction (M i) x) := by
  unfold approximateAction
  simp only [labelMap_neg]
  exact (w.quasi_toBinaryLabels L I).map_neg (fun i x ↦ labelMap (M i) (toPrimePowerLabels L x))

end CompatibleRadixScale

end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels
