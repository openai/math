module

public import OAI.NumberTheory.Langlands.MGL.UnipQ
import OAI.MeasureTheory.Langlands.QuotientHaarExistence
import OAI.Topology.Langlands.SubgroupSecondCountable

/-! The local unipotent quotient measure satisfies the fiber integration formula. -/

public section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.MGL

open MeasureTheory.Langlands

variable (n : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K]

lemma isQHaar_unipLocalQ :
    IsQHaar (unip n K).subtype (unipHaar n (stdCharacter K).haar)
      (localHaar n K) (unipLocalQ n K) :=
  isQHaar_qHaar isClosed_unip.isClosedEmbedding_subtypeVal _ _

lemma ae_unipLocalQ : ae (unipLocalQ n K) = ae (localHaar n K) :=
  ae_qHaar isClosed_unip.isClosedEmbedding_subtypeVal _ _

lemma unipLocalQ_ne_zero : unipLocalQ n K ≠ 0 := by
  rw [← ae_neBot, ae_unipLocalQ]
  infer_instance

lemma finite_unipLocalQ_zero : IsFiniteMeasure (unipLocalQ 0 K) := by
  constructor
  rw [Set.univ_unique]
  exact measure_singleton_lt_top

end OAI.NumberTheory.Langlands.MGL
