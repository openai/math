module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.AV
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Comparing markings

* Comparing equal marked complex structures: an isogeny and Lie
  identification, respecting rational periods (analytically) and rational
  directions (algebraically).
* Marked complex structures are polarizable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.AGp

open Matrix CategoryTheory AlgebraicGeometry

variable {S T : Scheme.{0}} {G : AGp S} {H : AGp T} {s : S.pt ℂ} {t : T.pt ℂ}
variable {n : Type*} [Fintype n]

namespace Mark

section

variable (m : G.Mark s n) (m' : H.Mark t n) (e : m.J = m'.J)

/-- Lie identification. -/
def compare : G.Lie s ≃ₗ[ℂ] H.Lie t :=
  let l := m.real.symm.trans m'.real
  { l with map_smul' := linear_of_map_I l.toLinearMap (by
      intro v
      change m'.real (m.real.symm _) = _ • m'.real (m.real.symm _)
      rw [i_symm, e, i]) }

lemma compare_apply (v : G.Lie s) : m.compare m' e v = m'.real (m.real.symm v) := rfl

lemma compare_symm : (m.compare m' e).symm = m'.compare m e.symm := rfl

lemma compare_real (v : n → ℝ) : m.compare m' e (m.real v) = m'.real v := by
  rw [compare_apply, LinearEquiv.symm_apply_apply]

lemma compare_rat (v : n → ℚ) : m.compare m' e (m.rat v) = m'.rat v :=
  compare_real ..

lemma compare_rep [DecidableEq n] :
    m.Rep m' (m.compare m' e).toLinearMap 1 :=
  ⟨fun v => by rw [one_mulVec]; exact compare_rat ..⟩

lemma compare_period (v : n → ℂ) : m.compare m' e (m.period v) = m'.period v := by
  induction v using reIm with
  | _ x y =>
    rw [period_split, period_split, compare_real, e]

lemma compare_mem_latticeQ (v : G.Lie s) :
    m.compare m' e v ∈ H.latticeQ t ↔ v ∈ G.latticeQ s := by
  obtain ⟨w,rfl⟩ := m.real.surjective v
  rw [compare_real, mem, mem]

lemma compare_mem_lattice (hm : m.Integral) (hm' : m'.Integral) (v : G.Lie s) :
    m.compare m' e v ∈ H.lattice t ↔ v ∈ G.lattice s := by
  obtain ⟨w,rfl⟩ := m.real.surjective v
  rw [compare_real, hm', hm]

end

section

variable [ExpTheory] [HomTheory]
variable {k : Type} [Field k] [IsAlgClosed k] {A B : AGp (Sp k)} {q : (Sp k).pt ℂ}
variable (m : A.Mark q n) (m' : B.Mark q n) (e : m.J = m'.J)
variable (ha : A.AbVar) (hb : B.AbVar)

include ha hb

lemma exists_compare_iso (hm : m.Integral) (hm' : m'.Integral) :
    ∃ f : A ≅ B, f.hom.d q = (m.compare m' e).toLinearMap :=
  HomTheory.fullIso ha hb _ (m.compare_mem_lattice m' e hm hm')

lemma exists_compare_hom :
    ∃ a : ℕ, 0 < a ∧ ∃ f : A ⟶ B, f.d q = a • (m.compare m' e).toLinearMap :=
  HomTheory.fullQ ha hb _ (fun _ => (m.compare_mem_latticeQ m' e _).mpr)

lemma exists_isogeny_pair (h : m.J = m'.J) :
    ∃ (f : A ⟶ B) (g : B ⟶ A) (d : ℕ),
      0 < d ∧ f ≫ g = d • 𝟙 A ∧ g ≫ f = d • 𝟙 B := by
  obtain ⟨a, ha', f, hf⟩ := m.exists_compare_hom m' h ha hb
  obtain ⟨b, hb', g, hg⟩ := m'.exists_compare_hom m h.symm hb ha
  rw [← compare_symm m m' h] at hg
  refine ⟨f, g, a*b, Nat.mul_pos ha' hb', ha.d_injective q ?_, hb.d_injective q ?_⟩
  · dsimp only
    rw [d_comp, hf, hg, d_nsmul, d_id, mul_comm]
    rw [LinearMap.smul_comp, LinearMap.comp_smul, mul_smul]
    simp
  · dsimp only
    rw [d_comp, hf, hg, d_nsmul, d_id]
    rw [LinearMap.smul_comp, LinearMap.comp_smul, mul_smul]
    simp

lemma compare_extend (v : A.ratLie) :
    ∃ w : B.ratLie, B.extend q w = m.compare m' e (A.extend q v) := by
  obtain ⟨a, ha', f, hf⟩ := m.exists_compare_hom m' e ha hb
  refine ⟨(a : k)⁻¹ • f.d _ v, ?_⟩
  rw [LinearMap.map_smulₛₗ, ← d_extend, hf, map_inv₀, map_natCast, LinearMap.smul_apply,
    ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr ha'.ne')]
  rfl

end

end Mark

namespace Riemann

variable (P : G.Riemann s) (m : G.Mark s n)

/-- Matrix of the Riemann form in a marking. -/
def matrix : Matrix n n ℚ :=
  of fun i j => P.ratForm (m.basisRat i) (m.basisRat j)

lemma matrix_apply (i j : n) : (P.matrix m i j : ℝ) = P.form (m.basisReal i) (m.basisReal j) := by
  simp [matrix]

lemma matrix_transpose : (P.matrix m)ᵀ = -P.matrix m := by
  ext i j
  apply Rat.cast_injective (α := ℝ)
  rw [transpose_apply, neg_apply, Rat.cast_neg, matrix_apply, matrix_apply, P.skew]

lemma form_real (x y : n → ℝ) :
    P.form (m.real x) (m.real y) = x ⬝ᵥ ((P.matrix m).map Rat.cast *ᵥ y) := by
  rw [m.real_sum x, map_sum, LinearMap.sum_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, m.real_sum y, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm, ← matrix_apply]
  rfl

lemma matrix_mul_J_posDef :
    ((P.matrix m).map Rat.cast * m.J).PosDef := by
  have h (x y : n → ℝ) :
      x ⬝ᵥ ((P.matrix m).map Rat.cast * m.J) *ᵥ y =
        P.form (m.real x) (Complex.I • m.real y) := by
    rw [← mulVec_mulVec, ← form_real, m.i]
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · classical
    ext i j
    rw [conjTranspose_apply, star_trivial]
    have e (i j) := h (Pi.single i 1) (Pi.single j 1)
    simp only [mulVec_single_one, single_dotProduct, col_apply, one_mul] at e
    rw [e, e, P.skew, P.skew_I, neg_neg]
  · intro x hx
    rw [star_trivial, h]
    exact P.pos _ (m.real.map_ne_zero_iff.mpr hx)

end Riemann

lemma Mark.exists_matrix [RiemannTheory] (m : G.Mark s n) (hg : G.AbVar) :
    ∃ F : Matrix n n ℚ, Fᵀ = -F ∧ (F.map Rat.cast * m.J).PosDef :=
  let ⟨P⟩ := hg.exists_riemann s
  ⟨P.matrix m, P.matrix_transpose m, P.matrix_mul_J_posDef m⟩

end OAI.NumberTheory.Transcendence.AGp
