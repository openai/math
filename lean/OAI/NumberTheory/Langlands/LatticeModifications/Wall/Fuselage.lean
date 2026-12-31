module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Surface
public import OAI.NumberTheory.Langlands.AG.GD.WhiskerLine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Payload
public import OAI.NumberTheory.Langlands.AG.Space.External
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest

/-!
# The product plane

A lug carries a groupoid to the raw groupoid `S.gd l`. We need also
a variant twisted to the layer (`r` abstracting its closed fibre) and
with payload (`P`, a point for ordinary, the weighted-peak projective
payload otherwise). For the latter the action will come from level one
via a `GD.Action`.

Here is our terminology:

* `plane Z` = product of lug Z and payload;
* `jet Z h` = product after twist to level h;
* `down` : jet → plane;
* `turn` : jet → jet (swivel);
* `fork` : plane → plane or jet → jet, along a lug map.

Naming: `down` space map; `downMap` groupoid map.

We record compatibility of equivariant line pullbacks around some of
these squares. Cup Cart is needed only for a projection from each space
to its level groupoid.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory GD

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)]

structure Fuselage (S : Shape R) (l : ℕ) (P : Payload R.k) where
  high : 1 ≤ (l : ℕ∞)
  rotor : (S.gd 1).Action (prod.fst (Y := P.space))

namespace Fuselage

variable {S : Shape R} {l : ℕ} {P : Payload R.k}
  (B : Fuselage S l P)
  (Z : Lug S l) {W : Lug S l}

abbrev plane (_B : Fuselage S l P) (Z : Lug S l) :=
  Z.space ×ₛ P.space

abbrev floor := Z.gdMap.trans (S.forgetMap B.high)

abbrev planeAct := B.rotor.whisker (B.floor Z)

abbrev planeG : GD (B.plane Z) := (B.planeAct Z).gd

abbrev vector : B.plane Z ⟶ S.atlas l := prod.fst ≫ Z.map

abbrev vectorMap : (B.planeG Z).Map (S.gd l) (B.vector Z) :=
  (B.planeAct Z).map.trans Z.gdMap

variable {r r' : Reed S} (h : l ≤ r.level) (h' : l ≤ r'.level)

abbrev jet (_B : Fuselage S l P) (Z : Lug S l) {r : Reed S} (h : l ≤ r.level) :=
  (Z.twist r h).space ×ₛ P.space

abbrev jetAct :=
  B.rotor.whisker ((Z.twist_equivariant h).map.trans (B.floor Z))

abbrev jetG : GD (B.jet Z h) := (B.jetAct Z h).gd

abbrev tail : B.jet Z h ⟶ r.Y := prod.fst ≫ (Z.twist r h).map

abbrev tailMap : (B.jetG Z h).Map r.act.gd (B.tail Z h) :=
  (B.jetAct Z h).map.trans (Z.twist r h).gdMap

abbrev down : B.jet Z h ⟶ B.plane Z := prod.map (Z.twistMap h) (𝟙 _)

def downMap : (B.jetG Z h).Map (B.planeG Z) (B.down Z h) :=
  (B.rotor.equivariant_whisker_whisker (Z.twist_equivariant h).map rfl).map

lemma down_square :
    IsPullback (B.tail Z h) (B.down Z h) (r.focus h) (B.vector Z) :=
  (prod.map_fst_pb _ _).paste_horiz (Z.twist_pullback h).flip

section
variable (t : r.Map r')
abbrev turn : B.jet Z h ⟶ B.jet Z h' := prod.map (Z.swivel t h h') (𝟙 _)

lemma turn_square :
    IsPullback (B.tail Z h) (B.turn Z h h' t) t.f (B.tail Z h') :=
  (prod.map_fst_pb _ _).paste_horiz (Z.swivel_pullback t h h').flip

@[reassoc] lemma turn_down :
    B.turn Z h h' t ≫ B.down Z h' = B.down Z h := by
  ext A x : 2
  exact Prod.ext (congrArg (·.app x.1) (Z.swivel_twistMap t h h')) rfl

omit [ChowBM R.k] [Biv (Space R.k)] in
lemma turn_arr :
    (Z.swivel_equivariant t h h').map.arr ≫ (Z.twist_equivariant h').map.arr =
      (Z.twist_equivariant h).map.arr := by
  change (GD.Map.trans _ _).arr = _
  rw [← Reframe.Equivariant.gd_trans]
  exact Reframe.Equivariant.gd_congr _ _ (Z.swivel_twistMap t h h')

def turnMap : (B.jetG Z h).Map (B.jetG Z h') (B.turn Z h h' t) :=
  (B.rotor.equivariant_whisker_whisker (Z.swivel_equivariant t h h').map (by
    change _ ≫ (Z.twist_equivariant h').map.arr ≫ _ = _
    rw [← Category.assoc,turn_arr]; rfl)).map

lemma turn_pull (x) :
    linePull (B.turnMap Z h h' t) (linePull (B.downMap Z h') x) =
      linePull (B.downMap Z h) x := by
  have e := B.turn_down Z h h' t
  have u := turn_arr Z h h' t
  rw [← linePull_trans]
  refine congrArg (fun f : _ →ₗ[ℝ] _ => f x)
    (linePull_eq_of_arr _ _ ((B.planeAct Z).arr_ext _ _ ?_ ?_))
  · ext A a : 2
    exact congrArg (·.app a.val.1) u
  · rw [e]

end

section
variable {Z} (g : Lug.Hom Z W)

abbrev fork : B.plane Z ⟶ B.plane W := prod.map g.f (𝟙 _)
abbrev jetFork : B.jet Z h ⟶ B.jet W h := prod.map (g.twist _ _) (𝟙 _)

lemma fork_square : IsPullback prod.fst (B.fork g) g.f prod.fst :=
  prod.map_fst_pb _ _

lemma jetFork_square : IsPullback prod.fst (B.jetFork h g) (g.twist r h) prod.fst :=
  prod.map_fst_pb _ _

lemma fork_over : B.fork g ≫ B.vector W = B.vector Z := by
  rw [vector,← Category.assoc,← (B.fork_square g).w,Category.assoc,g.over]

lemma jetFork_over : B.jetFork h g ≫ B.tail W h = B.tail Z h := by
  rw [tail,← Category.assoc,← (B.jetFork_square h g).w,Category.assoc,
    g.twist_map]

lemma fork_down : IsPullback (B.jetFork h g) (B.down Z h) (B.down W h) (B.fork g) :=
  prod.map_pb (g.twist_pullback r h) IsPullback.of_id_fst

lemma fork_arr :
    g.eqv.map.arr ≫ (B.floor W).arr = (B.floor Z).arr := by
  change _ ≫ W.gdMap.arr ≫ _ = Z.gdMap.arr ≫ _
  rw [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  change (g.eqv.map.trans W.equivariant.map).arr = _
  rw [← g.eqv.gd_trans]
  exact Reframe.Equivariant.gd_congr _ Z.equivariant g.over

def forkMap : (B.planeG Z).Map (B.planeG W) (B.fork g) :=
  (B.rotor.equivariant_whisker_whisker g.eqv.map (B.fork_arr g)).map

omit [ChowBM R.k] [Biv (Space R.k)] in
lemma jetFork_arr :
    (g.twist_equivariant r h).map.arr ≫ (W.twist_equivariant h).map.arr =
      (Z.twist_equivariant h).map.arr ≫ g.eqv.map.arr := by
  change (GD.Map.trans _ _).arr = (GD.Map.trans _ _).arr
  rw [← Reframe.Equivariant.gd_trans,← Reframe.Equivariant.gd_trans]
  exact Reframe.Equivariant.gd_congr _ _ (g.twist_pullback r h).w

def jetForkMap : (B.jetG Z h).Map (B.jetG W h) (B.jetFork h g) :=
  (B.rotor.equivariant_whisker_whisker (g.twist_equivariant r h).map (by
    change _ ≫ (W.twist_equivariant h).map.arr ≫ (B.floor W).arr = _
    rw [← Category.assoc,jetFork_arr,Category.assoc,fork_arr]
    rfl)).map

lemma fork_pull (x) :
    linePull (B.jetForkMap h g) (linePull (B.downMap W h) x) =
      linePull (B.downMap Z h) (linePull (B.forkMap g) x) := by
  rw [← linePull_trans, ← linePull_trans]
  refine congrArg (fun f : _ →ₗ[ℝ] _ => f x)
    (linePull_eq_of_arr _ _ ((B.planeAct W).arr_ext _ _ ?_ ?_))
  · ext A a : 2
    exact congrArg (·.app a.val.1) (jetFork_arr h g)
  · rw [(B.fork_down h g).w]

end

section
variable {Z} [ChartChow R.k] [Good (pt R.k)]

lemma plane_stage [ChartedAPI R.k] (p : P.Valid) (z : Z.Surface) :
    Cup.Stage (S.gd l) (B.planeG Z) (B.vector Z) where
  charted := z.chart.prod p.pqp.charted
  proper := (p.proper.base (prod.isPullback _ _).flip).comp z.proper
  cart := ⟨_, (Cup.Cart.action (B.planeAct Z)).trans Z.cart⟩

lemma jet_stage [ChartedAPI R.k] [Brooke.Bay R] [NeZero l]
    (p : P.Valid) (z : Z.Surface) (c : Charted r.Y) :
    Cup.Stage r.act.gd (B.jetG Z h) (B.tail Z h) where
  charted := (z.chart.pullback c (Brooke.Bay.raw S l).charted
    (Z.twist_pullback h)).prod p.pqp.charted
  proper := (B.plane_stage p z).proper.base (B.down_square Z h).flip
  cart := ⟨_, (Cup.Cart.action (B.jetAct Z h)).trans
    (show Cup.Cart (Z.twist r h).gdMap from
      (Z.twist r h).equivariant.cart_of_level rfl)⟩

end

end Fuselage
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
