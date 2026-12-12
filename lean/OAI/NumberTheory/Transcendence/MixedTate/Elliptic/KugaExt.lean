module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KugaOps
public import OAI.NumberTheory.Transcendence.Geo.An.ImageDensity
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Open Kuga integrality and extensionality
-/

public section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Model

variable {M n : ℕ} (S : Model M)

instance integral_kuga (n : ℕ) : IsIntegral (S.kuga n).X := by
  have : CManifold ((S.kuga n).pt Qc) := ⟨fun x => ⟨_, S.pureDim_kuga n x⟩⟩
  have := S.connected_kuga n
  have := (S.kuga n).irreducibleSpace_of_complex Qc
  have := Smooth.isReduced (S.kuga n).π
  exact isIntegral_of_irreducibleSpace_of_isReduced _

lemma kuga_eq_iff_unif {A : SchFT ℚ} {f g : S.kuga n ⟶ A} :
    f = g ↔ ∀ w, f.pt (S.unif w) = g.pt (S.unif w) := by
  refine ⟨by rintro rfl _; rfl, fun h => SFT.Hom.ext_geom Qc fun p => ?_⟩
  obtain ⟨w,rfl⟩ := S.surj_unif n p
  exact h w

lemma dense_unif {U : Set (S.kuga n).X} (hU : IsOpen U) (hne : U.Nonempty) :
    Dense {w : KCover n | (S.unif w).val.support ∈ U} := by
  have : CManifold (KCover n) := ⟨fun x => ⟨_, pureDim_kCover n x⟩⟩
  refine Scheme.pt.dense_hol_preimage
    (fun w => regAt_subtype_val.comp (S.chart_unif w).regAt) hU ?_
  obtain ⟨p,hp⟩ := (S.kuga n).π.exists_geom_of_locallyClosed Qc hne hU.isLocallyClosed
  obtain ⟨w,rfl⟩ := S.surj_unif n p
  exact ⟨w,hp⟩

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Model
