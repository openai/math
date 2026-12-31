module

public import OAI.NumberTheory.Langlands.Cyl
public import OAI.NumberTheory.Langlands.CompactUnitary
import OAI.NumberTheory.Langlands.QuotientSeparation
import OAI.LieTheory.Langlands.Units

/-!
# Cylindrical characters
-/

public section

namespace OAI.NumberTheory.Langlands.URep

open LieTheory.Langlands

open TimeGroup
open scoped Matrix.Norms.Frobenius

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma cylSmooth_ρ_comp (X : URep G) (p : TimeGroup K →ₜ* G) :
    CylSmooth (fun z => X.ρ (p z)) :=
  cylSmooth_comp_hom isC_val (X.matrixG.comp p)

lemma cylSmooth_char_comp (X : URep G) (p : TimeGroup K →ₜ* G) :
    CylSmooth (fun z => X.char (p z)) :=
  (X.cylSmooth_ρ_comp p).clm (Matrix.traceLinearMap _ ℝ ℂ).toContinuousLinearMap

lemma cylSmooth_char (X : URep (TimeGroup K)) : CylSmooth X.char :=
  X.cylSmooth_char_comp (ContinuousMonoidHom.id _)

lemma cylSmooth_char_snd (X : URep K) : CylSmooth (fun z : TimeGroup K => X.char z.2) :=
  X.cylSmooth_char_comp (ContinuousMonoidHom.snd _ _)

lemma cylSmooth_coeff_comp (X : URep G) (p : TimeGroup K →ₜ* G) (i j) :
    CylSmooth (fun z => X.ρ (p z) i j) :=
  (X.cylSmooth_ρ_comp p).clm (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap

end OAI.NumberTheory.Langlands.URep
