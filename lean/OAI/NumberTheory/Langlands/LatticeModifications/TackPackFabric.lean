module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reprises
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.Calibration.Directions
public import OAI.NumberTheory.Langlands.Law.Calc
public import OAI.NumberTheory.Langlands.TensorMeasured

/-!
# Automatic funding of ribbons
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Lab

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
lemma cloth [Law.Calc] [TensorMeasured N] : Fabric N := by
  constructor
  intro ι L V a p ha h
  obtain ⟨e, he⟩ := ha
  have st := a.staffed he
  have := st.finite
  obtain ⟨h₁,h₂⟩ := h he L.base L.base_mem
  obtain ⟨c₁, r₁, b₁⟩ := Calibration.vector_of_dir h₁
  obtain ⟨c₂, r₂, b₂⟩ := Calibration.vector_of_dir h₂
  refine ⟨?_, r₁+r₂, ?_⟩
  · exact fun _ _ _ t => Complex.ext (c₁ t) (c₂ t)
  · intro X
    rw [st.bench.fare_eq L.base_mem X, add_mul]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (b₁ X) (b₂ X))

end OAI.NumberTheory.Langlands.LatticeModifications
