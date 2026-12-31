module

public import OAI.NumberTheory.Langlands.LatticeModifications.Eye
public import OAI.NumberTheory.Langlands.LatticeModifications.Weft
public import OAI.NumberTheory.Langlands.LatticeModifications.PushPD
public import OAI.NumberTheory.Langlands.LatticeModifications.BoundedAction

/-! # Creation and reading at a center -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
open AG Space uBranch

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] (σ : E ≃ E)
    {w : List (Step n E)} (c : Mosaic w) {a t l : ℕ}
    (r : MarkRange w a t l) (z : Postmark p k n σ a)
    [ChowBM k] [Biv (Space k)] [ChainOrientation p k n E] [TileOrientation p k n E]

variable (l) in
/-- Cut supported on the eye. -/
def blink : Op (c.lid p k σ l) :=
  (c.weft p k).base (c.eye_pb ..)

variable (l) in
/-- Self intersection of the eye. -/
def halo : Op (𝟙 (c.eye p k σ l)) :=
  (c.blink p k σ l).base (.of_horiz_isIso_mono ⟨rfl⟩)

variable {p k σ}

def stitch : Op (bounded p k σ w a).toPt :=
  bounded.act (c.create p k) z.atom

variable [Good (pt k)] [Orientation k]

def tear (x : Op (bounded p k σ w a).toPt) : ℚ :=
  z.weight (bounded.act (Corr.transpose (c.create p k)) x) / c.selfScalar

variable [JetOrientation p k n E] [MarkerOrientation p k n E]
    (p k n E)

class TearLaw : Prop where
  pd_stitch {σ : E ≃ E} {w : List (Step n E)} (c : Mosaic w)
      {a t l : ℕ} (r : MarkRange w a t l) (z : Postmark p k n σ a) :
    bounded.pd t l (c.stitch z) =
      ((c.blink p k σ l).thenAs (flatOp (c.look r z)) rfl).post _ (c.glance_pieceProject r z)
  pd_tear {σ : E ≃ E} {w : List (Step n E)} (c : Mosaic w)
      {a t l : ℕ} (r : MarkRange w a t l) (z : Postmark p k n σ a)
      (x : Op (bounded p k σ w a).toPt) (h : x.HasDegree (-c.dim : ℤ)) :
    ((bounded.pd t l x).base (c.views_pb ..)).thenAs (flatOp (c.select r z)) rfl =
      (c.tear z x) • (c.halo p k σ l).thenAs (flatOp (c.look r z)) rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
