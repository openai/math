module

public import OAI.NumberTheory.Langlands.LocalDefs

/-!
# Local parameters: basic laws

Presentation/fit to the stabilizers, Galois and time (Paper 2 Theorem 25.1.1).
More setup including upper numbering and change of field will be in separate modules.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
open _root_.NumberField WeilDegree _root_.Topology

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [FullLocal K]

namespace Prolong
variable {K} {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

/-- The basic finite-place presentation laws. -/
structure FinLaw {v : FinPlace F} (P : Prolong K ι v) : Prop where
  range_locFin : Set.range P.locFin = P.D
  locW_injective : Function.Injective P.locW
  proj_surjective : Function.Surjective P.proj
  gal_locFin (x) : ZF.gal K ι (P.locFin x) = P.loc.galMap (LocalWeil.toGalois _ (P.proj x.1))
  time_locFin (x) : (P.locFin x).1 = LocalWeil.ntime _ (P.proj x.1)
  degree_proj (w) : LocalWeil.degree _ (P.proj w) = .ofAdd (deg w)
  q_eq : q P.W = v.q
  left_cont (r : ℝ) : UpperRam.ram (W := P.W) r = ⨅ s < r, UpperRam.ram s

/-- The basic archimedean presentation laws. -/
structure InfLaw {v : InfinitePlace F} (P : Prolong K ι v) : Prop where
  range_locInf : Set.range P.locInf = P.D
  locInf_injective : Function.Injective P.locInf
  gal_locInf (x) : ZF.gal K ι (P.locInf x) = P.loc.galMap (LocalWeil.toGalois _ x)
  time_locInf (x) : (P.locInf x).1 = LocalWeil.ntime _ x

end Prolong

/-- Basic local laws at every place. -/
class FullLocalBasic : Prop where
  finite {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : FinPlace F} (P : Prolong K ι v) : P.FinLaw
  infinite {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : InfinitePlace F} (P : Prolong K ι v) : P.InfLaw

namespace Prolong
variable {K} [FullLocalBasic K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

section
variable {v : FinPlace F} (P : Prolong K ι v)

lemma finLaw : P.FinLaw := FullLocalBasic.finite P

lemma range_locFin : Set.range P.locFin = P.D := P.finLaw.range_locFin

lemma locFin_mem (x) : P.locFin x ∈ P.D :=
  show P.locFin x ∈ (P.D : Set _) from P.range_locFin ▸ Set.mem_range_self x

lemma locW_injective : Function.Injective P.locW := P.finLaw.locW_injective

lemma proj_surjective : Function.Surjective P.proj := P.finLaw.proj_surjective

lemma gal_locFin (x) :
    ZF.gal K ι (P.locFin x) = P.loc.galMap (LocalWeil.toGalois _ (P.proj x.1)) :=
  P.finLaw.gal_locFin x

lemma time_locFin (x) : (P.locFin x).1 = LocalWeil.ntime _ (P.proj x.1) :=
  P.finLaw.time_locFin x

lemma degree_proj (w) : LocalWeil.degree _ (P.proj w) = .ofAdd (deg w) :=
  P.finLaw.degree_proj w

lemma q_eq : q P.W = v.q := P.finLaw.q_eq

end

section
variable {v : InfinitePlace F} (P : Prolong K ι v)

lemma infLaw : P.InfLaw := FullLocalBasic.infinite P

lemma range_locInf : Set.range P.locInf = P.D := P.infLaw.range_locInf

lemma locInf_mem (x) : P.locInf x ∈ P.D :=
  show P.locInf x ∈ (P.D : Set _) from P.range_locInf ▸ Set.mem_range_self x

lemma locInf_injective : Function.Injective P.locInf := P.infLaw.locInf_injective

lemma gal_locInf (x) :
    ZF.gal K ι (P.locInf x) = P.loc.galMap (LocalWeil.toGalois _ x) :=
  P.infLaw.gal_locInf x

lemma time_locInf (x) : (P.locInf x).1 = LocalWeil.ntime _ x :=
  P.infLaw.time_locInf x

end

end Prolong
end OAI.NumberTheory.Langlands
