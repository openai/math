module

public import OAI.NumberTheory.Transcendence.Geo.An.Plots
import Mathlib.Analysis.Analytic.Polynomial

/-! # Complex points of the affine line over ℚ -/

@[expose] public section
noncomputable section

namespace AlgebraicGeometry.Sp

open Filter Topology OAI.NumberTheory.Transcendence.Analytic Polynomial

lemma qLine_hol (z : ℂ) :
    HolAt (fun t => pt (eval₂RingHom (algebraMap ℚ ℂ) t)) z :=
  regAt_pt_iff.mpr (regAt_pi'.mpr <| Eventually.of_forall fun _ p =>
    holAt_of_analyticAt (analyticAt_id.aeval_polynomial p))

/-- Coordinate on the analytic affine line over ℚ. -/
def qLine : ℂ ≃ₜ (Sp ℚ[X]).pt ℂ where
  toFun z := pt (eval₂RingHom (algebraMap ℚ ℂ) z)
  invFun x := x.toRingHom X
  left_inv z := by simp
  right_inv x := by
    rw [← pt_toRingHom x]
    simp only [toRingHom_pt]
    congr 1
    apply Polynomial.ringHom_ext
    · intro q
      simp only [coe_eval₂RingHom, eval₂_C]
      exact DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ ℂ) (x.toRingHom.comp C)) q
    · simp
  continuous_toFun := continuous_iff_continuousAt.mpr fun z => (qLine_hol z).continuousAt
  continuous_invFun := continuous_toRingHom_apply _ _

lemma qLine_apply (z : ℂ) :
    qLine z = pt (eval₂RingHom (algebraMap ℚ ℂ) z) := rfl

lemma qLine_symm_apply (x) : qLine.symm x = x.toRingHom X := rfl

variable {k : Reg}

lemma regAt_qLine (z : ℂ) : RegAt k qLine z := (qLine_hol z).mono k.le_hol

lemma regAt_qLine_symm (x) : RegAt k qLine.symm x := regAt_toRingHom_apply x X

lemma qLine_map {A : Type} [CommRing A] [Algebra ℚ A] (s : A →+* ℂ) (x : A) :
    (Sp.map (eval₂RingHom (algebraMap ℚ A) x)).pt (pt s) = qLine (s x) := by
  apply qLine.symm.injective
  rw [qLine.symm_apply_apply]
  simp [qLine_symm_apply]

/-- The qLine identification restricted to an open set. -/
def qDisk (U : TopologicalSpace.Opens ℂ) : C(U,(Sp ℚ[X]).pt ℂ) :=
  ⟨fun z => qLine z.1, qLine.continuous.comp continuous_subtype_val⟩

variable (U : TopologicalSpace.Opens ℂ)

lemma qDisk_apply (z : U) : qDisk U z = qLine z.1 := rfl

lemma regAt_qDisk (z : U) : RegAt k (qDisk U) z :=
  (regAt_qLine _).comp regAt_subtype_val

lemma isOpenEmbedding_qDisk : IsOpenEmbedding (qDisk U) :=
  qLine.isOpenEmbedding.comp U.isOpenEmbedding'

end AlgebraicGeometry.Sp
