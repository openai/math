module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Tear
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Decorate

/-! # Reading a decorated center -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
open AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
    {w : List (Step n E)} (c : Mosaic w) {a : ℕ}
    [ChowBM k] [Biv (Space k)] [ChainOrientation p k n E] [TileOrientation p k n E]
    (z : Postmark p k n σ a)

abbrev _root_.OAI.NumberTheory.Langlands.LatticeModifications.Postmark.anchor : pt k ⟶ latSpace p k n E :=
  z.peg ≫ bounded.last .. ≫ (ball ..).ι

abbrev loomPatch := pb (c.tileBase p k) z.anchor

variable [Good (pt k)] [Orientation k] [JetOrientation p k n E]
    [MarkerOrientation p k n E]

/-- Duality against decorated creation, with supports. -/
structure Answer (x : Op (bounded p k σ w a).toPt) (u : A (c.tile p k)) : Prop where
  integral (v : A (c.tile p k)) :
    A.pull z.anchor ((c.tileOrient p k).integral (u * v)) =
      z.weight (bounded.act (Corr.transpose (c.decorate p k v)) x) • 1
  pd {t l : ℕ} (r : MarkRange w a t l) :
    ((bounded.pd t l x).base (c.views_pb ..)).thenAs (flatOp (c.select r z)) rfl =
      (A.pull (c.iris p k σ l) u).thenAs (flatOp (c.look r z))
        rfl


variable (p k n E)

class DecorateLaw : Prop where
  stitch {σ : E ≃ E} {w : List (Step n E)} (c : Mosaic w)
      {a t l : ℕ} (r : MarkRange w a t l) (z : Postmark p k n σ a)
      (u : A (c.tile p k)) :
    bounded.pd t l (bounded.act (c.decorate p k u) z.atom) =
      (((c.blink p k σ l).thenAs (A.pull (c.iris p k σ l) u)
          (Category.id_comp _)).thenAs (flatOp (c.look r z)) rfl).post _
        (c.glance_pieceProject r z)
  answer {σ : E ≃ E} {w : List (Step n E)} (c : Mosaic w)
      {a : ℕ} (z : Postmark p k n σ a)
      (q : ℤ) (x : Op (bounded p k σ w a).toPt)
      (hx : x.HasDegree (q - wordDim w)) :
    ∃ ψ : A (c.loomPatch z), ψ.HasDegree q ∧
      (q = c.dim → ψ =
        A.pull (pb.fst ..)
          (c.tear z x • (c.weft p k).base (c.tileChain_self p k))) ∧
      ∀ u, A.pull (pb.fst ..) u = ψ → c.Answer z x u

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
