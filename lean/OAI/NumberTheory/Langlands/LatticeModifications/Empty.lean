module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPostmark
public import OAI.NumberTheory.Langlands.LatticeModifications.PushPD

/-! # Marker atlas in the empty word -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space uBranch

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    [PerfectRing k p] (n : ℕ) (E : Type)

class Pristine : Prop where
  etale {σ : E ≃ E} {a t : ℕ} {l : ℕ∞}
    (r : MarkRange ([] : List (Step n E)) a t l) :
    Etale (pieceProject p k σ ([] : List (Step n E)) a t l)

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]
    [JetOrientation p k n E] [MarkerOrientation p k n E]

class PristinePD : Prop where
  prescribed {σ : E ≃ E} {a t l : ℕ}
    (r : MarkRange ([] : List (Step n E)) a t l) (z : Postmark p k n σ a) :
    pd t l z.mark (Op.unit _) = flatOp _

end OAI.NumberTheory.Langlands.LatticeModifications
