module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Laws
public import OAI.NumberTheory.Langlands.Sb.SbPair
public import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.IndepPair.PairSlice
public import OAI.NumberTheory.Langlands.CutTilt

/-!
# Spectator stability

The call in a regular interval, at a vertical test, with a vertical tilt,
doesn't change (except rank scaling) on tensoring with an inert
spectator interval. See `Stage.Stable`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
namespace Stage

variable {M : ModeAlg} {N C : Ac.{0}}
variable [Tensor N] [Abel C] [Tensor C] (S : Stage M N C)
variable [Measured C]

/-- Vertical raw call in the regular interval [a,b], intersected
with the regular cuts, at strike t. -/
def call {w : Ctx Noise} {E : N} {a b : Sb (S.room w E)}
    (X : M.Sq w.pos) (hab : a ≤ b) (J : CutTilt (RankIcc hab)) (t : ℝ) : ℝ :=
  ⨆ v : {v : RankIcc hab // S.Regular w E v.val},
    S.d X v.val.val - S.d X a + J.bonus v.val - t * rk v.val

variable [TensorMeasured C]

def cells (w w' : Ctx Noise) (E F : N) :
    IndepPair (Sb (S.room w E)) (Sb (S.room w' F)) (Sb (S.room (w.pair w') (E ⊗ₒ F))) :=
  let e := S.join w w' E F
  let p := Sb.pair (S.room w E) (S.room w' F)
  .ofSup (fun x => e.sub (p.left x)) (fun y => e.sub (p.right y))
    (by intros; rw [map_sup, map_sup]) (by intros; rw [map_sup, map_sup])
    (by rw [map_bot, map_bot]) (by rw [map_bot, map_bot])
    (by rw [map_top, map_top]) (by rw [map_top, map_top])
    (fun x y => by
      rw [← map_inf]
      exact ((len C).sb_push_monic e.hom_monic _).trans (p.rk_inf x y))

theorem cells_rect {w w' : Ctx Noise} {E F : N}
    (a : Sb (S.room w E)) (c : Sb (S.room w' F)) :
    (S.cells w w' E F).rect a c = S.rect a c := by
  change (S.join ..).sub ((tRight _).sub a) ⊓ (S.join ..).sub ((tLeft _).sub c)
    = (S.join ..).sub (a.tensor c)
  rw [← map_inf, Sb.tensor_eq_inf]

structure Stable : Prop where
  stripe {w w' E F a b c d}
      (ha : S.Regular w E a) (hb : S.Regular w E b)
      (hc : S.Regular w' F c) (hd : S.Regular w' F d)
      (h : a ≤ b) (k : c ≤ d) :
      S.g _ _ (S.rect a d ⊔ S.rect b c) =
        S.g _ _ (S.rect a d) + S.g _ _ (S.rect b c) - S.g _ _ (S.rect a c)
  call_left {w w' E F a b c d}
      (ha : S.Regular w E a) (hb : S.Regular w E b)
      (hc : S.Regular w' F c) (hd : S.Regular w' F d)
      (h : a ≤ b) (k : c ≤ d)
      {X : M.Sq w.pos} (hw : Nonempty w.pos) (hX : M.PSD X)
      (J : CutTilt (RankIcc h)) (hJ : J.Uses fun v => S.Regular _ _ v.val) (t : ℝ) :
      let p := S.cells w w' E F
      S.call (Matrix.fromBlocks X 0 0 0) (p.cell_le h k)
          (J.refMap (p.slice h k).left) t =
        S.call X h J t * (rk d - rk c)
  call_right {w w' E F a b c d}
      (ha : S.Regular w E a) (hb : S.Regular w E b)
      (hc : S.Regular w' F c) (hd : S.Regular w' F d)
      (h : a ≤ b) (k : c ≤ d)
      {X : M.Sq w'.pos} (hw : Nonempty w'.pos) (hX : M.PSD X)
      (J : CutTilt (RankIcc k)) (hJ : J.Uses fun v => S.Regular _ _ v.val) (t : ℝ) :
      let p := S.cells w w' E F
      S.call (Matrix.fromBlocks 0 0 0 X) (p.cell_le h k)
          (J.refMap (p.slice h k).right) t =
        S.call X k J t * (rk b - rk a)

end Stage
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
