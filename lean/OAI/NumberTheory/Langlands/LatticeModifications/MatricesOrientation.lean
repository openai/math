module

public import OAI.NumberTheory.Langlands.LatticeModifications.ChainOps
public import OAI.NumberTheory.Langlands.LatticeModifications.WordDim
public import OAI.NumberTheory.Langlands.AG.Strong
public import OAI.NumberTheory.Langlands.AG.Op.Bind

/-! # Chain orientation from chosen step orientations -/

@[expose] public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {u v w : List (Step n E)}

variable [BM (Space k)] [Biv (Space k)]

variable (p k n E) in
/-- Data of orientations for single-step chain spaces. We will use the
canonical ones (via ordinary Grassmannians). -/
class ChainOrientation where
  step (s : Step n E) : Op (chain.src p k [s])

variable [ChainOrientation p k n E]

namespace chain
variable (p k)

/-- Orientation relative to the input lattice. -/
def orient : (w : List (Step n E)) → Op (src p k w)
  | [] => (BEquiv.iso _).op
  | s :: u => (ChainOrientation.step s).thenAs
      ((orient u).base (isPullback p k [s] u).flip) left_src

lemma orient_nil :
    orient p k ([] : List (Step n E)) = (BEquiv.iso _).op := by rw [orient]

lemma orient_cons (s : Step n E) :
    orient p k (s::u) = (ChainOrientation.step s).thenAs
      ((orient p k u).base (isPullback p k [s] u).flip) left_src := by rw [orient]

end chain

variable (p k n E) in
/-- Basic properties asked of a chain orientation. -/
class ChainOrientationLaws : Prop where
  proper (s : Step n E) : BProper (chain.src p k [s])
  strong (s : Step n E) :
    (ChainOrientation.step (p := p) (k := k) s).Strong (-s.dim : ℤ)

end OAI.NumberTheory.Langlands.LatticeModifications
