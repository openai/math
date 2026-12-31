module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CenterBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Weft
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Octet
import OAI.NumberTheory.Langlands.AG.FamilyUnary

/-!
# Flattening the arena for a center

It is an ordinary chain space over the base of auxiliaries.
Intersecting in there with the tile weft amounts to replacing
that chain space with a tile.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

variable (c : S.Center)

def _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roster.orchardSeed (R : Roster) : pt R.k ⟶ latSpace R.p R.k R.n R.E :=
  latSpace.stdHom .. ≫ latSpace.F R.p R.k R.n 1 R.σ

abbrev trail : S.arena ⟶ chain R.p R.k c.profile.word :=
  S.plain ≫ pi.π _ c.i ≫ pb.fst .. ≫ pb.fst ..

lemma trail_pb : IsPullback c.trail S.arenaAccent (chain.src ..)
    (toPt _ ≫ R.orchardSeed) := by
  let := c.unique
  have s := S.split_arena.paste_horiz ((center_pb _).paste_horiz
    (pi.unary_pb (fun i => toPt (S.plainSlot i)) c.i))
  exact s.paste_horiz ((pb.isPullback ..).paste_horiz (pb.isPullback ..))

abbrev orchard := pb (c.a.tileChain R.p R.k) c.trail

abbrev blossom : c.orchard ⟶ c.a.tile R.p R.k := pb.fst ..

abbrev bark : c.orchard ⟶ S.arena := pb.snd ..

lemma blossom_pb : IsPullback c.blossom c.bark (c.a.tileChain R.p R.k) c.trail :=
  pb.isPullback ..

lemma orchard_pb : IsPullback c.blossom (c.bark ≫ S.arenaAccent) (c.a.tileBase R.p R.k)
    (toPt _ ≫ R.orchardSeed) := c.blossom_pb.paste_vert c.trail_pb

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChainOrientation R.p R.k R.n R.E]

section
variable [JetOrientation R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]
  [TrimOrientLaws R]

set_option backward.isDefEq.respectTransparency.types false in
lemma trail_orient : S.arenaOrient =
    S.auxOrient.thenAs ((chain.orient ..).base c.trail_pb) rfl := by
  let := c.unique
  have h : BRep (toPt (S.plainSlot c.i)) :=
    ((chain.src_proper R.p R.k c.profile.word).rep.base (pb.isPullback ..)).base
      (pb.isPullback ..)
  rw [S.arenaOrient_split,Op.tuple,Op.family_unary _ _ h,plainOrient]
  simp only [Op.base_base]
  rfl
end

variable [TileOrientation R.p R.k R.n R.E]

def prune : Op c.bark :=
  (c.a.weft R.p R.k).base c.blossom_pb

def orchardOrient : Op c.orchard.toPt :=
  S.arenaOrient.thenAs c.prune rfl

variable [JetOrientation R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]
  [TrimOrientLaws R] [TileOrientationLaws R.p R.k R.n R.E]

lemma orchard_orient : c.orchardOrient =
    S.auxOrient.thenAs ((c.a.tileOrient ..).base c.orchard_pb) rfl := by
  rw [orchardOrient,c.trail_orient,prune, ← c.a.orient_weft R.p R.k,
    Op.thenAs_base _ _ (chain.src_proper ..).rep (c.a.tileChain_proper ..).rep
      c.trail_pb c.blossom_pb rfl]
  exact Op.assoc _ _ _ (TrimOrientLaws.aux S).rep ((chain.src_proper ..).rep.base c.trail_pb)
    ((c.a.tileChain_proper ..).rep.base c.blossom_pb) rfl rfl rfl rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
