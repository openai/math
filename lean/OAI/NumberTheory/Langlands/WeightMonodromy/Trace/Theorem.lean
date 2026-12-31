module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.Expansion.Permutation
public import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.Recognition
public import OAI.NumberTheory.Langlands.Endpoint
import OAI.NumberTheory.Langlands.TraceLabel
import OAI.NumberTheory.Langlands.TraceUniform
import OAI.NumberTheory.Langlands.FRep.TensorMatch.Full
import OAI.NumberTheory.Langlands.FRep.TraceOK.TensorOK
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.FRep.Subrep

/-!
# Individual fields, constituents, labels
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Trace

open FRep

section

variable [PNT.FrobeniusDensity]

theorem constituentField (G : Gram) : ConstituentFieldTheorem where
  integralBound hx hr _ hv :=
    let ⟨c⟩ := exists_expansion hx
    c.subquotient G hr hv

theorem constituent [RecognitionTheorem] (J : RankJ) (G : Gram) : ConstituentTheorem where
  toConstituentFieldTheorem := constituentField G
  compareConstituents hx hy hr h _ hs hv := by
    obtain ⟨c⟩ := exists_expansion hx
    obtain ⟨d⟩ := exists_expansion hy
    obtain ⟨i, e⟩ := c.exists_iso hs hv
    obtain ⟨j, hj⟩ := c.permutation d G J hr (RecognitionTheorem.transfer hx hy hr h) h i
    exact ⟨_, d.simple j, (d.embeds j).isSubquotient, hj.congr e.symm (.refl _)⟩

theorem label [RecognitionTheorem] [ConstituentTheorem] : LabelTheorem :=
  label_of_constituents TraceOK.tensorOK

end

theorem independence [TraceTheorem] : TraceIndependence :=
  traceIndependence_of_trace TensorMatch.full

/-- Putting it all together, listing main inputs. -/
theorem reduction [UniformFieldTheorem] [PoweredTrace] [PNT.FrobeniusDensity] [IndFrobAPI]
    (J : RankJ) (G : Gram) : TraceIndependence :=
  letI := J.recognition
  letI := constituent J G
  letI := label
  letI := trace_of_uniform
  independence

end OAI.NumberTheory.Langlands.WeightMonodromy.Trace
