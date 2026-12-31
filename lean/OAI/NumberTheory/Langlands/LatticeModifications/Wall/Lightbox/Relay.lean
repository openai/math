module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Pack
public import OAI.NumberTheory.Langlands.LatticeModifications.BoundedAction

/-!
# Packet monomials commute with full marked transports
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {i : R.I} {a : ℕ}

abbrev fieldOf (R : Roster) (w : List (Step R.n R.E)) (a : ℕ) :=
  bounded R.p R.k R.σ w a

abbrev pathOf (R : Roster) (w : List (Step R.n R.E)) (a : ℕ) :=
  bounded.path R.p R.k R.σ w a

abbrev crossOf (R : Roster) (u v : List (Step R.n R.E)) (a : ℕ) :=
  pb (pair.fst R.p R.k u v) (pathOf R u a)

abbrev firstOf (R : Roster) (u v : List (Step R.n R.E)) (a : ℕ) :=
  pb.snd (pair.fst R.p R.k u v) (pathOf R u a)

abbrev afterOf (R : Roster) (u v : List (Step R.n R.E)) (a : ℕ) :=
  bounded.after R.p R.k R.σ u v a

variable (S)

/-- As in `term`, with same auxiliaries but allowing a different bounded piece
input (e.g. at another word). -/
def sideTerm (i : R.I) (e : (S.profile i).Aux → ℕ) {X : Space R.k} (x : Op X.toPt) :
    Op (X ×ₛ S.auxiliary).toPt :=
  x.thenAs ((Op.capOut (S.trimPower i e) _ S.auxOrient).base (prod.isPullback _ _).flip) rfl

/-- The full marked correspondence action with auxiliary factors:
go to incidence retaining auxiliaries, then push to second.
-/
def relay {u v : List (Step R.n R.E)} {a : ℕ} (α : Corr R.p R.k u v)
    (x : Op (fieldOf R u a ×ₛ S.auxiliary).toPt) :
    Op (fieldOf R v a ×ₛ S.auxiliary).toPt :=
  (x.thenAs ((α.base (pb.isPullback _ (pathOf R u a))).base
    (prod.map_fst_pb ..)) (show _ = toPt _ from rfl)).post
    (prod.map (afterOf R u v a) (𝟙 _)) rfl

structure Relays : Prop where
  proper_field (u) (a) : BProper (fieldOf R u a).toPt
  proper_aux : BProper S.auxiliary.toPt
  proper_first (u v) (a) : BProper (firstOf R u v a)
  proper_after (u v) (a) : BProper (afterOf R u v a)
  proper_map {u v} {a b} (f : fieldOf R u a ⟶ fieldOf R v b) :
    BProper (prod.map f (𝟙 S.auxiliary))
  high (i : R.I) (e : (S.profile i).Aux → ℕ) (u) :
    (S.profile i).dim u < e u → S.trimPower i e = 0
  transport {u v} {a b} (f : fieldOf R u a ⟶ fieldOf R v b) (i e) (x) :
    sideTerm S i e (x.post f (show _ = toPt _ from rfl)) =
      (sideTerm S i e x).post (prod.map f (𝟙 _)) rfl
  act {u v} {a} (α : Corr R.p R.k u v) (i e) (x : Op (fieldOf R u a).toPt) :
    sideTerm S i e (bounded.act α x) = relay S α (sideTerm S i e x)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
