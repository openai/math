module

public import OAI.NumberTheory.Langlands.CohomPrism
public import OAI.NumberTheory.Langlands.QuatStr.Gauss

/-!
# Wick pair readout in rotated axes

Read (after complexification) the Ω-pair in rotated coordinates:
a simple basis convention, determinant one by `QuatStr.det_q` (the rows
are `row q` and `row (q*j)`, so products are unchanged, as are all
diagonal substitutions).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open LinearAlgebra.Langlands

open Harmonic FundamentalCurve Sites Forms Lift
open scoped Quaternion

/-- A linear combination on a complexified doublet. -/
def row {V : Type*} [AddCommGroup V] [Module ℝ V] (q : ℍ) :
    Complexif (V × V) →ₗ[ℂ] Complexif V :=
  (⟨q.re,q.imI⟩ : ℂ) • Complexif.map (LinearMap.fst ℝ V V) +
    (⟨q.imJ,-q.imK⟩ : ℂ) • Complexif.map (LinearMap.snd ℝ V V)

variable {k : Type} [Field k] [Points k]
variable {G : Ground} {H : Harmonic G.K}
  (A : Album k G H) {P : Permission G.Z} (X : (A.D P).Test) (N : Cutoff)

local notation "Q" => legQuat H.quat P.n
open QuatStr

lemma row_wickC (q x) :
    row q (A.wickC X N x) =
      Complexif.map ((A.leaf P).formsAt X) ((Q).gauss q (H.legB N P.n x)) := by
  rw [change_q,map_add,map_smul,map_smul,row]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,wickC,LinearMap.comp_apply]
  congr 2
  all_goals
    ext
    · rw [Complexif.map_re,Flash.positive_re,Complexif.map_re,gauss_re,map_smul,map_smul ((A.leaf P).formsAt X)]
      first | (rw [map_one]; rfl) | (rw [op_j]; rfl)
    · rw [Complexif.map_im,Flash.positive_im,Complexif.map_im,gauss_im,
        smul_neg,map_neg,map_neg,map_smul,map_smul ((A.leaf P).formsAt X)]
      first | (rw [map_one]; rfl) | (rw [op_j]; rfl)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
