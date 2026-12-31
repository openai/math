module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Festival
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Synthesis
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Currency

/-!
# Bare centers attend the festival
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

variable {R : Roster} {S : Shape R}
  {c : S.Center}

lemma Chronicle.braided [S.NoAux] (k : c.Chronicle) : k.flare.Braided ⟨1⟩ where
  maker := (mul_one _).symm
  graph := by rw [k.graph]; exact map_one _
  scale := c.a.selfScalar_ne
  degree e _ := by
    let : IsEmpty (Fin k.flare.base.profile.m) := c.bare
    right
    refine ⟨0, MvPolynomial.isHomogeneous_one _ _, ?_⟩
    rw [zero_add, Finset.sum_of_isEmpty, add_zero]
    rfl

open AG Space Reservoir
open scoped Flume
variable
  [Flume] [TileOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E] [JetOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E] [ChernAPI R.k]
  [ReelBase R] [ReelLegend R]
  {l : ℕ} (d : c.Radium l)

lemma Radium.twilled (b : d.chronicle.Blue) (A : Ordnance S) (n)
    (clip : A.T.Clips n) (ex : A.N = .exactOnly S) (p : A.D.Portrait) (a : A.Epoch) :
    d.chronicle.Twilled A n where
  listed := clip
  loose := by rw [ex]; exact Model.loose_exact _
  glimmer := d.glimmer _ _ _
  trade := b.trade _ _ clip ex p a

lemma Radium.twilled_of_usable (b : d.chronicle.Blue) (A : Ordnance S) (n)
    (u : A.Usable) (a : A.Epoch) : d.chronicle.Twilled A n :=
  d.twilled b A n (.inl u.solid) u.exactOnly u.portrait a

variable [S.NoAux] [MarkActionLaws R.p R.k R.n R.E] [WTProgram R]
  [AmberAPI R]

lemma Radium.bare (t : d.chronicle.Treasure) {r} (w : wellspring.Fits r) :
    d.chronicle.Blue ∧ d.chronicle.flare.BlueAmber d.chronicle ∧
      d.chronicle.flare.Festival r := by
  have br := d.chronicle.braided
  have blue := br.blueAmber (d.twilled t.blue)
  refine ⟨t.blue, blue, ?_⟩
  exact {
    tour := d.chronicle.tour d.warp
    jets := by
      intro A u a _ ν bal pos g F v _ _ _ n i
      exact t.burst pos (.inl u.solid) bal F v i
    ready := t.ready w
    amber := AmberAPI.amber (k := d.chronicle) br fun A u a _ n => by
      have tw := d.twilled_of_usable t.blue A n u a
      refine ⟨tw,tw.trade,fun y hv i _ => ?_⟩
      exact ⟨.refl tw.trade a.body hv _ _, .inl ⟨inferInstance,rfl,rfl,rfl⟩⟩
    weave_homog := br.weave_homog
    blue := ⟨_,t.blue,blue⟩
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
