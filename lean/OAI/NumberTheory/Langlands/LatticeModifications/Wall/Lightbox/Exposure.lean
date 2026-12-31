module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Gallery

/-!
# Certificate linking EO of calibrated input with Legend
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {i : R.I} {a : ℕ}

variable [JetOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E]

variable (L : SlotLevel (S.profile i).word)

abbrev Photo := EO (galleryAct L).gd (selected L)

/-- The EO on the universal marker palette is identified by its
ordinary operation. A chosen sheet of that palette is given by Wrap. -/
structure Shows : Prop where
  branch : Branch (mark L)
  wrap : Nonempty (palette.Wrap (mark L))
  closed : IsClosed (selected L)
  degree (x : Photo L) (j : ℤ) : EO.HasDegree x j ↔ (EO.op x).HasDegree j
  bijective : Function.Bijective (EO.op : Photo L →ₗ[ℚ] _)

variable [ReelBase R] [ReelLegend R] [TrayAPI R.p R.k R.n R.E]
variable {q : Eon} (h : q.Valid S a) (i : R.I)

open Classical in
def print (x : Bundle S i a) : (h.node i Unit).E :=
  ∑ e, h.legend i e.exp (x e)

/-- Actual pullback to the raw node, universally as EO. -/
def Charged : Prop :=
  ∀ (w : palette.Wrap (mark (h.height i))) (x : Bundle S i a) (y : Photo (h.height i)),
    EO.op y = w.focus (interpret _ x) →
      EO.pull (displayMap h i) (display_selected h i) y = print h i x

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
