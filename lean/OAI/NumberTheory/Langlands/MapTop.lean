module

public import OAI.NumberTheory.Langlands.ParabolicMap
public import OAI.NumberTheory.Langlands.ParabolicTop

/-!
# Entrywise map on subgroups is continuous or a closed embedding
-/

public section

open Topology

namespace OAI.NumberTheory.Langlands

variable {n : ℕ} {R S : Type} [CommRing R] [TopologicalSpace R]
  [CommRing S] [TopologicalSpace S] {f : R →+* S}

namespace Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)

lemma continuous_parabolicMap (hf : Continuous f) : Continuous (s.parabolicMap f) :=
  (hf.generalLinearGroup_map.comp continuous_subtype_val).subtype_mk _

lemma continuous_unipotentMap (hf : Continuous f) : Continuous (s.unipotentMap f) :=
  (hf.generalLinearGroup_map.comp continuous_subtype_val).subtype_mk _

lemma continuous_lowerMap (hf : Continuous f) : Continuous (s.lowerMap f) :=
  (hf.generalLinearGroup_map.comp continuous_subtype_val).subtype_mk _

lemma continuous_lowerUnipotentMap (hf : Continuous f) : Continuous (s.lowerUnipotentMap f) :=
  (hf.generalLinearGroup_map.comp continuous_subtype_val).subtype_mk _

variable [IsTopologicalRing R] [T2Space R]

lemma isClosedEmbedding_parabolicMap (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (s.parabolicMap f) :=
  .of_comp .subtypeVal
    (hf.generalLinearGroup_map.comp s.isClosed_parabolic.isClosedEmbedding_subtypeVal)

lemma isClosedEmbedding_unipotentMap (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (s.unipotentMap f) :=
  .of_comp .subtypeVal
    (hf.generalLinearGroup_map.comp s.isClosed_unipotent.isClosedEmbedding_subtypeVal)

lemma isClosedEmbedding_lowerMap (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (s.lowerMap f) :=
  .of_comp .subtypeVal
    (hf.generalLinearGroup_map.comp s.isClosed_lower.isClosedEmbedding_subtypeVal)

lemma isClosedEmbedding_lowerUnipotentMap (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (s.lowerUnipotentMap f) :=
  .of_comp .subtypeVal
    (hf.generalLinearGroup_map.comp s.isClosed_lowerUnipotent.isClosedEmbedding_subtypeVal)

end Blocks

namespace MGL

lemma continuous_mirabMap (hf : Continuous f) : Continuous (mirabMap (n := n) f) :=
  (hf.generalLinearGroup_map.comp continuous_subtype_val).subtype_mk _

lemma isClosedEmbedding_mirabMap [IsTopologicalRing R] [T2Space R] (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (mirabMap (n := n) f) :=
  .of_comp .subtypeVal
    (hf.generalLinearGroup_map.comp isClosed_mirab.isClosedEmbedding_subtypeVal)

end MGL

end OAI.NumberTheory.Langlands
