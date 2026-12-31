module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Writer
public import OAI.NumberTheory.Langlands.LatticeModifications.Slice.Stem
import OAI.NumberTheory.Langlands.AG.Op.RightFactor

/-!
# Tests on actual centers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open AG AG.Space _root_.CategoryTheory MvPolynomial Rialto

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
  [TileOrientation R.p R.k R.n R.E]
  (c : S.Center)
  {Y : Space R.k}

/-- A proper cycle-equivalence model X of center Y which maps into Moss
compatibly with the bare flags. We can always take the pullback itself,
but may want to perfect for example. -/
structure Shoot (g : Y ⟶ c.carpet) where
  X : Space R.k
  toMoss : X ⟶ c.nap
  toCenter : X ⟶ Y
  cover : BEquiv toCenter
  map : c.nap ⟶ c.carpet
  silk : c.a.Silk R.p R.k map
  square : toMoss ≫ map = toCenter ≫ g

def shoot (g : Y ⟶ c.carpet) {v : c.nap ⟶ c.carpet} (silk : c.a.Silk R.p R.k v) :
    c.Shoot g :=
  ⟨pb v g, pb.fst ..,pb.snd ..,silk.equiv.base (pb.isPullback ..),_,silk,(pb.isPullback ..).w⟩

def pleat (z : c.Quill) :=
  (c.trim z).ι ≫ c.profile.castVelvet c.a R.k

def curl (z : c.Quill) (e : c.profile.Aux → ℕ) : A (c.trim z).C :=
  A.pull (c.trim z).ι (∏ i, c.panels ⟨c.i,.inr i⟩ ^ e i)

namespace Shoot

open Slice

variable {c} {g : Y ⟶ c.carpet} (s : c.Shoot g)

def tile := s.toMoss ≫ c.a.mossTile ..

def orient : Op s.X.toPt :=
  (flatOp Y.toPt).thenAs s.cover.op rfl

variable {a t l : ℕ} {r : MarkRange c.profile.word a t l}
  {ζ : Postmark R.p R.k R.n R.σ a}

abbrev Leaf (r : MarkRange c.profile.word a t l) (ζ : Postmark R.p R.k R.n R.σ a) :=
  Rut c.a r ζ s.tile

omit [Good (pt R.k)] in
lemma leaf_exists {j} (tie : ζ.Seal j) :
    ∃ u : s.Leaf r ζ, u.Based j :=
  rut_exists _ _ _ _ (by rw [tile, Category.assoc, (c.a.moss_pb ..).w]; rfl) tie

variable
  [ChainOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E]

/-- Slice-integral of bounded marked class x times an auxiliary class h.
Uses its oriented sheet pull and the actual normalized degree. -/
def period (u : s.Leaf r ζ) (x : S.Scroll c.i a) (h : A Y) : ℚ :=
  spot (s.orient.integral
    (u.trip (bounded.pd t l x) * A.pull s.toCenter h))

variable [FlatBasic R.k]
  {x : S.Scroll c.i a} {p : c.TintPoly}

lemma trip (d : Stem c.a r ζ) (u : s.Leaf r ζ) (hp : c.Witness ζ x p) :
    u.trip (bounded.pd t l x) =
      A.pull s.toCenter (A.pull g (aeval c.leg p)) := by
  rw [u.trip_pd d hp, tile, A.pull_comp, Mosaic.pull_dye, Category.comp_id,
      ← A.pull_comp, ← s.square, A.pull_comp s.toMoss s.map, comp_aeval_apply c.leg,
      show (fun i => A.pull s.map (c.leg i)) = _ from funext s.silk.tint]
  rfl

lemma period_eq (d : Stem c.a r ζ) (u : s.Leaf r ζ) (hp : c.Witness ζ x p)
    (hy : BProper Y.toPt) (h : A Y) :
    s.period u x h =
      spot ((flatOp Y.toPt).integral (A.pull g (aeval c.leg p) * h)) := by
  erw [period, s.trip d u hp, ← map_mul,
      ← Op.integral_post s.orient hy s.cover.proper rfl, orient, Op.thenEquiv_post hy.rep]

lemma bare {s : c.Shoot (𝟙 _)} (d : Stem c.a r ζ) (u : s.Leaf r ζ) (hp : c.Witness ζ x p)
    (hy : BProper c.carpet.toPt) :
    s.period u x 1 = spot (c.cut p) := by
  rw [s.period_eq d u hp hy, mul_one, A.pull_id]
  rfl

lemma marker [ChernAPI R.k]
    {z : c.Quill} {s : c.Shoot (c.pleat z)} (d : Stem c.a r ζ) (u : s.Leaf r ζ)
    (hp : c.Witness ζ x p) (hy : BProper (c.trim z).C.toPt) (e) :
    s.period u x (c.curl z e) = c.card z (c.tensor p e) := by
  rw [s.period_eq d u hp hy, curl, pleat, A.pull_comp, ← map_mul, comp_aeval_apply,
      show (fun i => A.pull _ (c.leg i)) = _ from c.pull_leg,
      ← c.tensor_eval]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Shoot
