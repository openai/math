module

public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.WireSys.ReplicaDense

/-! Attainment passes to a complete closure of a family union. -/

namespace OAI.NumberTheory.Langlands.WireSys.Sub

open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C}

/-- Here the dense family need not be directed. -/
public theorem attained_of_closure_family {ι : Type*} (U : ι → S.Sub)
    (V : S.Sub) [V.sys.Complete]
    (h : ∀ i, (U i).sys.Attained) (hUV : ∀ i, U i ≤ V)
    (hd : ∀ ⦃X⦄ ⦃p : S.pred X⦄, V.mem p → p ∈ closure {q | ∃ i, (U i).mem q}) :
    V.sys.Attained := by
  apply Attained.of_bound 1 zero_le_one
  intro X Y hy p
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨q, ⟨i,hq⟩, d⟩ := Metric.mem_closure_iff.mp (hd (V.incl_mem p)) _ he
  have := h i
  obtain ⟨x, hx⟩ := (U i).sys.descend hy (X := X) ⟨q,hq⟩
  refine ⟨⟨q, hUV i hq⟩, ⟨inclusion (hUV i) x, ?_⟩, d⟩
  rw [one_mul]
  exact hx

end OAI.NumberTheory.Langlands.WireSys.Sub
