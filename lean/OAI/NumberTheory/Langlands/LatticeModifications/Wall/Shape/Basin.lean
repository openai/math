module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.SkinAPI.Skin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.BatanAPI
public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
import OAI.NumberTheory.Langlands.LatticeModifications.BatanContact
import OAI.NumberTheory.Langlands.AG.GD.TilePort
import OAI.NumberTheory.Langlands.AG.RA.Real

/-!
# Bare arena exhibit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


open AG AG.Space GD _root_.CategoryTheory

namespace Shape
variable {R : Roster} {S : Shape R}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)]
  [ChainOrientation R.p R.k R.n R.E] [ChernAPI R.k]
variable {l : ℕ} [NeZero l]


/-- Some baseline geometry. -/
class Veranda (S : Shape R) : Prop where
  arena : PerfectQP S.arena
  dim : DimLE S.arena (S.dim : ℤ)
  atlas (l : ℕ) [NeZero l] : PerfectQP (S.atlas l)
  tileBase (l : ℕ) [NeZero l] : (S.gd l).TileBase

/-- Package up the inputs to an arena exhibit (see `exhibit`) with a single
price on the middle stage. -/
structure Basin (h : S.Fits 1 l) where
  B : S.Batan
  Z : Space R.k
  X : Space R.k
  Y : Space R.k
  t : Z ⟶ S.arena
  w : X ⟶ Z
  g : X ⟶ S.trim 1
  sq : IsPullback g w (S.leave 1) t
  u : Y ⟶ X
  p : Y ⟶ S.atlas l
  s : IsPullback p u (S.bridge h) g
  cz : PerfectQP Z
  d : ℕ
  hd : DimLE Z d
  ht : PQPProper t
  G : GD X
  H : GD Y
  F : G.Map (S.street 1) g
  P : H.Map (S.gd l) p
  cF : Cup.Cart F
  cP : Cup.Cart P
  U : H.Map G u
  e : P.arr ≫ (S.bridgeMap h).arr = U.arr ≫ F.arr
  x : G.lineR
  b : RA Z
  hb : G.stain x = RA.pull w b
  α : Op t
  ha : α.HasDegree ((S.dim : ℤ) - d)
  n : ℤ
  hn : n = S.overhead l + d
  y : ECy Y n
  hy : ECy.eval (𝟙 _) y =
    ((S.atlasOp l).thenAs (α.base (s.paste_vert sq).flip)
      (show p ≫ _ = toPt Y from rfl)).eval (ptClass _)

namespace Basin
variable {h : S.Fits 1 l} (D : Basin h)

abbrev price : D.H.lineR := linePull D.U D.x

variable [ChartedAPI R.k] [S.Veranda]


lemma cy : PerfectQP D.Y :=
  (Veranda.atlas l).pullback D.cz Veranda.arena.charted (D.s.paste_vert D.sq)

variable [ChartChowAPI R.k]

lemma proper : BProper D.t :=
  D.ht.bproper_of_target Veranda.arena

lemma eval [Good (S.atlas l)] :
    ECy.eval (𝟙 _) D.y =
      (D.α.base (D.s.paste_vert D.sq).flip).eval ((S.atlasOp l).eval (ptClass _)) := by
  rw [D.hy, Op.thenAs_eval _ _ _ (D.proper.base (D.s.paste_vert D.sq).flip).rep]

lemma cup [S.SkinAPI] (hp : D.price ∈ Cup.port D.H) :
    (S.rawDegree l).cup.app D.H D.p (List.replicate D.d D.price) D.y =
      RA.area S.arenaOrient (RA.integral D.α (D.b ^ D.d)) := by
  have := D.cy.good
  rw [price, ← List.map_replicate]
  apply SkinAPI.cup (m := 1) h D.sq D.s (.of_isIso _ (𝟙 _)) D.cy D.hd D.proper
    D.cF D.cP D.U (Category.id_comp _) (Category.id_comp _) D.e _ _ _ _ _ _ D.ha D.hn
  · intro; rw [push_id]; exact D.eval
  · simp
  · intro y hy; rw [(List.mem_replicate.mp hy).2]; exact hp
  · rw [List.map_replicate, List.prod_replicate, D.hb, map_pow]

end Basin

variable [ChartedAPI R.k] [S.Veranda] [ChartChowAPI R.k] [PierAPI R]

open Payload

namespace Batan

variable (B : S.Batan) (h : S.Fits 1 l) (w : S.Panel → ℝ)

/-- The bare exhibit: arena itself as arena stage. -/
@[instance_reducible]
def basin : Basin h where
  B := B
  Z := S.arena
  X := S.trim 1
  Y := S.atlas l
  t := 𝟙 _
  w := S.leave 1
  g := 𝟙 _
  sq := .of_id_fst
  u := S.bridge h
  p := 𝟙 _
  s := .of_id_fst
  cz := Veranda.arena
  d := S.dim
  hd := Veranda.dim
  ht := .of_isIso _
  G := S.street 1
  H := S.gd l
  F := GD.refl _
  P := GD.refl _
  cF := .refl _
  cP := .refl _
  U := S.bridgeMap h
  e := rfl
  x := B.trimPrice w
  b := ∑ j, S.signed w j • B.X j
  hb := B.leavePrice _
  α := Op.unit _
  ha := by rw [sub_self]; apply Op.unit_degree
  n := S.overhead l + S.dim
  hn := rfl
  y := (bare.here S l).water
  hy := by
    have := (Veranda.atlas (S := S) l).good
    rw [Op.unit_base, Op.thenAs_unit _ (.of_good _)]
    exact PierAPI.eval_here S l

lemma price : (B.basin h w).price =
    linePull (S.forgetMap h.le) (S.widthPrice w) :=
  B.bridgePrice h w

end Batan

lemma bareAPI [S.SkinAPI] [TileAPI R.k] [S.BatanLaw] : S.BareAPI where
  cup {l} h ho t w := by
    have : NeZero l := ⟨by exact_mod_cast h.right_pos.ne'⟩
    obtain ⟨B⟩ := BatanLaw.exists_batan ho
    have price : (bare.here S l).hrz h.le w = (B.basin h w).price := by
      rw [B.price]; exact linePull_refl _
    rw [price]
    have eqn := (B.basin h w).cup (t.mem_port (Veranda.tileBase l) _)
    refine (congrArg (fun x : ℝ => x / (S.dim.factorial : ℝ)) eqn).trans ?_
    change RA.area S.arenaOrient (RA.integral (Op.unit S.arena) ((∑ j, S.signed w j • B.X j) ^ S.dim)) /
      (S.dim.factorial : ℝ) = S.volume w
    rw [RA.integral_unit, B.area_signed]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero S.dim)

end Shape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
