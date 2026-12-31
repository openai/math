module

public import OAI.NumberTheory.Langlands.LatticeModifications.Normalization
import OAI.NumberTheory.Langlands.Witt.Normalize

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]

namespace Tag

lemma nonempty_normalization [CompleteSpace K] [IsAlgClosed K] (t : Tag p K) :
    Nonempty (Normalization t) := by
  obtain ⟨q,u,hn,he,h⟩ := t.primitive.exists_normalize
  exact ⟨⟨q, hn.trans_lt t.primitive.1, u, he, hn, fun _ a => (h _ a).2⟩⟩

end Tag

end OAI.NumberTheory.Langlands.LatticeModifications
