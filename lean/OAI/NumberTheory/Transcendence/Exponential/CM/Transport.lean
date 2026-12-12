module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Exponential.CM.Type
public import OAI.NumberTheory.Transcendence.Exponential.CM.PosDef

/-!
# Transport between vectors of equal type

Works on marked homology in plain rational coordinates. No field action
or primitivity is required. Given two nonzero vectors of equal simultaneous
spectral type, a rank-one map sending the first to the second lies in the
qbar-span of **rational** Hodge maps. Indeed, construct the map
using the polarization and observe that all its conjugates are Hodge;
then descend by traces.

This is useful both for numerical periods (all such vectors have
commensurable periods) and for motivated cycles (a tensor automorphism
compatible with Hodge maps acts on them by equal eigenvalues).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential
namespace CMType
open Matrix NumberField

variable {E m n : Type*}

/-- Span over the algebraic numbers of rational matrices lying in V. -/
def rationalSpan (V : Submodule ℂ (Matrix m n ℂ)) : Submodule qbar (Matrix m n ℂ) :=
  Submodule.span qbar {M ∈ V | ∃ A : Matrix m n ℚ, A.map Rat.cast = M}

section Descent

variable [Field E] [NumberField E]

private lemma alg (x : E →+* ℂ) (r : E) : x r ∈ qbar :=
  mem_algebraicClosure_iff.mpr
    (IsAlgebraic.algHom x.toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic r))

/-- All conjugates lie in V; therefore each comes from rational elements. -/
lemma descend {V : Submodule ℂ (Matrix m n ℂ)} (A : Matrix m n E)
    (h : ∀ x : E →+* ℂ, A.map x ∈ V) (x : E →+* ℂ) : A.map x ∈ rationalSpan V := by
  classical
  let b := Module.finBasis ℚ E
  let T i := A.map (fun z => b.traceDual.repr z i)
  have Tv (i) : (T i).map Rat.cast ∈ V := by
    have eq : (T i).map Rat.cast = ∑ y : E →ₐ[ℚ] ℂ, y (b i) • A.map y := by
      ext r c
      change algebraMap ℚ ℂ (b.traceDual.repr (A r c) i) = _
      rw [b.traceDual_repr_apply, Algebra.traceForm_apply, trace_eq_sum_embeddings]
      simp [Matrix.sum_apply, mul_comm]
    rw [eq]
    exact V.sum_mem (fun y _ => V.smul_mem _ (h y.toRingHom))
  have eq : A.map x = ∑ i, x (b.traceDual i) • (T i).map Rat.cast := by
    ext r c
    simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, T,
      map_sum, Rat.smul_def, map_mul, map_ratCast, smul_eq_mul, mul_comm]
        using (congrArg x (b.traceDual.sum_repr (A r c))).symm
  rw [eq]
  exact (rationalSpan V).sum_mem fun i _ =>
    (rationalSpan V).smul_mem ⟨_, alg x _⟩ (Submodule.subset_span ⟨Tv i, T i, rfl⟩)

end Descent

open scoped ComplexOrder

variable [Fintype n] [Fintype m]

/-- Complex subspace of maps intertwining the complex structures. -/
def intertwiners (J : Matrix n n ℝ) (K : Matrix m m ℝ) : Submodule ℂ (Matrix m n ℂ) where
  carrier := {A | A * (J.map Complex.ofReal) = (K.map Complex.ofReal) * A}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.add_mul, Matrix.mul_add, ha, hb]
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.smul_mul, Matrix.mul_smul, ha]

variable {J : Matrix n n ℝ} {K : Matrix m m ℝ}

lemma mem_intertwiners {A} : A ∈ intertwiners J K ↔
    A * (J.map Complex.ofReal) = (K.map Complex.ofReal) * A := Iff.rfl

lemma rational_intertwiner (A : Matrix m n ℚ) :
    A.map Rat.cast ∈ intertwiners J K ↔ A.map Rat.cast * J = K * A.map Rat.cast := by
  rw [mem_intertwiners, ← (map_injective Complex.ofReal_injective).eq_iff]
  have e : (A.map Rat.cast).map Complex.ofRealHom = A.map Rat.cast := by ext; simp
  rw [show Complex.ofReal = ⇑Complex.ofRealHom by rfl, Matrix.map_mul, Matrix.map_mul, e]

/-! ## Rank-one transport -/

/-- Rational alternating form, with F·J symmetric positive definite. -/
def Polarizes (J : Matrix n n ℝ) (F : Matrix n n ℚ) : Prop :=
  Fᵀ = -F ∧ ((F.map Rat.cast) * (J.map Complex.ofReal)).PosDef

variable {F : Matrix n n ℚ}

lemma polarizes_iff_real :
    Polarizes J F ↔ Fᵀ = -F ∧ (F.map Rat.cast * J).PosDef := by
  have e : (F.map Rat.cast).map Complex.ofRealHom = F.map Rat.cast := by ext; simp
  rw [Polarizes, ← posDef_map_ofReal_iff, show Complex.ofReal = ⇑Complex.ofRealHom by rfl,
    Matrix.map_mul, e]

lemma Polarizes.skew (h : Polarizes J F) :
    (F.map Rat.cast) * (J.map Complex.ofReal) =
      -((J.map Complex.ofReal)ᵀ * F.map Rat.cast) := by
  have hJ : (J.map Complex.ofReal)ᴴ = (J.map Complex.ofReal)ᵀ := by ext; simp
  have hF : (F.map (Rat.cast : ℚ → ℂ))ᴴ = -(F.map Rat.cast) := by
    calc
      _ = Fᵀ.map Rat.cast := by ext; simp
      _ = _ := by rw [h.1]; ext; simp
  rw [← h.2.isHermitian.eq, conjTranspose_mul, hJ, hF, Matrix.mul_neg]

variable [Field E] {v : n → E} {w : m → E} {p : CMType E}

lemma Pure.pairing_ne (hv : p.Pure J v) (hne : v ≠ 0) (h : Polarizes J F) (x : E →+* ℂ) :
    star (x ∘ v) ⬝ᵥ (F.map Rat.cast) *ᵥ (x ∘ v) ≠ 0 := by
  have ne := (h.2.dotProduct_mulVec_pos (comp_ne_zero x hne)).ne'
  rw [← mulVec_mulVec, hv x, mulVec_smul, dotProduct_smul] at ne
  exact right_ne_zero_of_smul ne

variable [NumberField E] [IsCMField E]

lemma Pure.exists_dual (hv : p.Pure J v) (hne : v ≠ 0) (h : Polarizes J F) :
    ∃ d : n → E, d ⬝ᵥ v = 1 ∧ ∀ x : E →+* ℂ,
      (x ∘ d) ᵥ* J.map Complex.ofReal = p.weight x • (x ∘ d) := by
  let v' := IsCMField.complexConj E ∘ v
  let u := v' ᵥ* F.map Rat.cast
  have mapped (x : E →+* ℂ) : x ∘ u = (x ∘ v') ᵥ* F.map Rat.cast := by
    have eF : (F.map Rat.cast).map x = F.map Rat.cast := by ext; simp
    rw [← eF]
    exact funext (x.map_vecMul _ _)
  have ne : u ⬝ᵥ v ≠ 0 := by
    let x : E →+* ℂ := Classical.ofNonempty
    rw [← map_ne_zero x, RingHom.map_dotProduct, mapped, ← dotProduct_mulVec,
      show x ∘ v' = star (x ∘ v) by ext; simp [v']]
    exact hv.pairing_ne hne h x
  refine ⟨(u ⬝ᵥ v)⁻¹ • u, by rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ ne], ?_⟩
  intro x
  have v'h : pᶜ.Pure J v' := hv.conj
  rw [show x ∘ ((u ⬝ᵥ v)⁻¹ • u) = x ((u ⬝ᵥ v)⁻¹) • (x ∘ u) from funext fun _ => map_mul _ _ _,
    smul_vecMul, mapped, vecMul_vecMul, h.skew, vecMul_neg, ← vecMul_vecMul, vecMul_transpose,
    v'h x, weight_compl, Pi.neg_apply, smul_vecMul, neg_smul, neg_neg, smul_comm]

/-- A rank-at-most-one map onto the target line, transporting v to w
and lying in the qbar-span of rational Hodge maps. -/
lemma Pure.transport (hv : p.Pure J v) (hne : v ≠ 0) (h : Polarizes J F)
    (hw : p.Pure K w) (x : E →+* ℂ) :
    ∃ A ∈ rationalSpan (intertwiners J K), A *ᵥ (x ∘ v) = x ∘ w ∧
      ∀ z, ∃ c : ℂ, A *ᵥ z = c • (x ∘ w) := by
  obtain ⟨d, hdv, hd⟩ := hv.exists_dual hne h
  have mapped (y : E →+* ℂ) : (vecMulVec w d).map y = vecMulVec (y ∘ w) (y ∘ d) := by
    ext
    exact map_mul y _ _
  refine ⟨_, descend (vecMulVec w d) ?_ x, ?_, ?_⟩
  · intro y
    rw [mem_intertwiners, mapped, vecMulVec_mul, mul_vecMulVec, hd y, hw y,
      vecMulVec_smul, smul_vecMulVec]
  · rw [mapped, vecMulVec_mulVec, ← RingHom.map_dotProduct, hdv, map_one]; simp
  · intro z; rw [mapped, vecMulVec_mulVec, op_smul_eq_smul]; exact ⟨_, rfl⟩

/-! ## Consequence for natural endomorphisms -/

/-- Compatibility of endomorphisms with rational Hodge maps. -/
def Compatible (J : Matrix n n ℝ) (K : Matrix m m ℝ) (S : Matrix n n ℂ) (T : Matrix m m ℂ) :
    Prop :=
  ∀ A : Matrix m n ℚ, A.map Rat.cast * J = K * A.map Rat.cast →
    A.map Rat.cast * S = T * A.map Rat.cast

lemma Compatible.extend {S T} (c : Compatible J K S T) {A}
    (hA : A ∈ rationalSpan (intertwiners J K)) : A * S = T * A := by
  induction hA using Submodule.span_induction with
  | mem M h =>
    rcases h with ⟨h, N, rfl⟩
    exact c _ ((rational_intertwiner _).mp h)
  | zero => simp
  | add _ _ _ _ ha hb => rw [Matrix.add_mul, Matrix.mul_add, ha, hb]
  | smul _ _ _ ha => rw [Matrix.smul_mul, Matrix.mul_smul, ha]

lemma Compatible.exists_eigen {S} (c : Compatible J J S S)
    (hv : p.Pure J v) (h : Polarizes J F) (x : E →+* ℂ) :
    ∃ a : ℂ, S *ᵥ (x ∘ v) = a • (x ∘ v) := by
  by_cases hz : v = 0
  · rw [hz, show x ∘ (0 : n → E) = 0 from funext fun _ => map_zero _]
    exact ⟨0, by simp⟩
  obtain ⟨A, hA, Av, hAx⟩ := hv.transport hz h hv x
  specialize hAx (S *ᵥ (x ∘ v))
  rwa [mulVec_mulVec, c.extend hA, ← mulVec_mulVec, Av] at hAx

lemma Compatible.transfer_eigen {S T} (c : Compatible J K S T)
    (hv : p.Pure J v) (hne : v ≠ 0) (h : Polarizes J F) (hw : p.Pure K w)
    {x : E →+* ℂ} {a : ℂ} (ha : S *ᵥ (x ∘ v) = a • (x ∘ v)) :
    T *ᵥ (x ∘ w) = a • (x ∘ w) := by
  obtain ⟨A, hA, Av, _⟩ := hv.transport hne h hw x
  rw [← Av, mulVec_mulVec, ← c.extend hA, ← mulVec_mulVec, ha, mulVec_smul]

end CMType
end OAI.NumberTheory.Transcendence.Exponential
