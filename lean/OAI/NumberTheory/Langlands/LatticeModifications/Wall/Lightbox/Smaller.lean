module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Negative
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Film
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Pan
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Exposure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Warm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Subpacket.Cut

/-!
# Smaller-supported year reading
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

open Subpacket Mint

variable {R : Roster} {S : Shape R} {i : R.I}
variable (L : SlotLevel (S.profile i).word)

lemma start_height [Subsingleton R.I] {a t m : ℕ}
    (h : MarkRange (S.profile i).word a t m) (l : ℕ) :
    let T := (startYear i h l).2.1.height i
    T.a = a ∧ T.t = t ∧ T.l = m ∧ T.s = m + S.buffer :=
  ⟨rfl,rfl,rfl,rfl⟩

abbrev narrower {T : Space R.k} {f : T ⟶ Packet S i L.a}
    (h : ClosedImm (entrance L f)) : Subbranch (hanging L) :=
  ⟨_, _, h, _, enters L f⟩

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E]

abbrev Micro (W : Subbranch (hanging L)) :=
  EO (palette.action W.act Unit).gd (palette.cap W.proj Unit)

structure Masked (W : Subbranch (hanging L)) : Prop where
  branch : Branch W.proj
  mask (w : palette.Wrap (mark L)) : Nonempty (W.Mask w)
  degree (x : Micro L W) (j : ℤ) : EO.HasDegree x j ↔ (EO.op x).HasDegree j
  bijective : Function.Bijective (EO.op : Micro L W →ₗ[ℚ] _)

structure Smaller : Prop where
  closed {T : Space R.k} {f : T ⟶ Packet S i L.a} :
    ClosedImm f → BProper f ∧ ClosedImm (entrance L f)
  proper {T : Space R.k} {f : T ⟶ Packet S i L.a} :
    BProper f → Negative L f
  masked (W : Subbranch (hanging L)) : Masked L W
  pan : Pan L

variable [ChowCharge R.k]
  [ReelBase R] [ReelLegend R] [TrayAPI R.p R.k R.n R.E]

/-- Smaller-supported operation at full year, recording recipe input and precision.
`b` exists uniquely by `Speaks`. -/
def Underprint (i : R.I) {a l : ℕ} (y : Years S a l) : Prop :=
  let h := y.2.1
  let L := h.height i
  ∀ (w : palette.Wrap (mark L)) (W : Subbranch (hanging L))
    (x : Op W.proj) (b : Bundle S i a), interpret L b = W.enlarge x →
    (∀ j, x.HasDegree j → b.Order j) ∧
    ∀ (m : W.Mask w) (z : Micro L W), EO.op z = m.wrap.focus x →
      Underlay (S.reel i a l Unit) y (print h i b)
        ((displayMap h i).trans m.equivariant.map) z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
