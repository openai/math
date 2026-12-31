module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Basin
public import OAI.NumberTheory.Langlands.AG.GD.WhiskerLine
import OAI.NumberTheory.Langlands.AG.ECy.CapGraph
import OAI.NumberTheory.Langlands.AG.GD.TilePort

/-!
# Extending an exhibit by a fixed fibre
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands


open _root_.CategoryTheory

namespace AG.ECy
/-! For perfect-QP spaces, capping lands in any degree. -/

variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)] [ChartChow k]
  [ChartedAPI k] [ChartChowAPI k] {X Y : Space k} [Good X] {f : Y ⟶ X}
  {m n : ℤ} {α : Op f}

lemma capGraph_iff_eval (hx : PerfectQP X) (hy : PerfectQP Y)
    (x : ECy X n) (y : ECy Y m) :
    CapGraph α x y ↔ eval (𝟙 _) y = α.eval (eval (𝟙 _) x) := by
  refine ⟨fun a => a hx.chart .of_id_fst, ?_⟩
  intro e U V _ u v g hu s
  have hv := hu.base (hy.rep hx.charted f) s
  rw [← etPull_eval_id hy hv, e]
  exact (etPull_act hx hy hu.domain α .of_id_fst hu.etale s _).trans
    (congrArg (α.act s) (etPull_eval_id hx hu x))

lemma eval_cap_pqp (hx : PerfectQP X) (hy : PerfectQP Y)
    (ha : α.HasDegree (n - m)) (x : ECy X n) :
    eval (𝟙 _) (cap α m x) = α.eval (eval (𝟙 _) x) := by
  rw [← capGraph_iff_eval hx hy]
  refine byGraph_spec (CapGraph α) ?_ (fun _ _ _ _ => CapGraph.add)
    (fun _ _ => CapGraph.smul) x
  intro z
  simp_rw [capGraph_iff_eval hx hy]
  have hz : α.eval (eval (𝟙 _) z) ∈ grade Y m :=
    by simpa only [Op.eval, sub_sub_cancel] using ha .of_id_fst (eval_grade (𝟙 _) z)


  obtain ⟨w, hw⟩ := exists_eval_id hy hz
  exact ⟨w, hw, fun _ e => eval_id_injective hy (e.trans hw.symm)⟩

end AG.ECy

namespace LatticeModifications.Wall

open AG AG.Space GD _root_.CategoryTheory

namespace Payload

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
  {P : Payload k} {Y : Space k}

abbrev prodOp (P : Payload k) (Y : Space k) : Op (prod.fst (Y := P.space) (X := Y)) :=
  P.op.base (prod.isPullback ..).flip

variable [ChartChow k] {n n' : ℤ}

abbrev swell (P : Payload k) (n' : ℤ) (y : ECy Y n) :=
  ECy.cap (P.prodOp Y) n' y

variable [Good (pt k)]

lemma Valid.prodDegree (hp : P.Valid) (Y : Space k) (h : n' = n + P.dim) :
    (P.prodOp Y).HasDegree (n - n') := by
  rw [show n - n' = -(P.dim : ℤ) by omega]
  exact hp.degree.base _

variable [ChartedAPI k]

lemma Valid.prodPQP (hp : P.Valid) (hy : PerfectQP Y) : PerfectQP (Y ×ₛ P.space) :=
  (hp.proper.base (prod.isPullback ..).flip).rep.domain hy

variable [ChartChowAPI k]

lemma Valid.eval_swell (hp : P.Valid) [Good Y] (hy : PerfectQP Y) (h : n' = n + P.dim)
    (y : ECy Y n) : ECy.eval (𝟙 _) (P.swell n' y) = (P.prodOp Y).eval (ECy.eval (𝟙 _) y) :=
  ECy.eval_cap_pqp hy (hp.prodPQP hy) (hp.prodDegree Y h) y

end Payload



namespace Shape
variable {R : Roster} {S : Shape R}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)]
  [ChainOrientation R.p R.k R.n R.E] [ChernAPI R.k]
variable {l : ℕ} [NeZero l]

/-- A payload with action over the level-one atlas. -/
structure Pontoon (S : Shape R) where
  payload : Payload R.k
  rudder : (S.gd 1).Action (prod.fst (Y := payload.space))

variable {h : S.Fits 1 l} (D : Basin h) (K : S.Pontoon)

namespace Pontoon

def Tiles : Prop :=
  ∀ {Y : Space R.k} {H : GD Y} {u : Y ⟶ S.atlas 1} (U : H.Map (S.gd 1) u),
    H.Tiled → H.TileBase →
    (K.rudder.whisker U).gd.Tiled ∧ (K.rudder.whisker U).gd.TileBase

abbrev pier (hl : (1 : ℕ∞) ≤ l) : K.payload.Pier S l where
  space := S.atlas l ×ₛ K.payload.space
  gd := (K.rudder.whisker (S.forgetMap hl)).gd
  base := prod.fst
  actor := (K.rudder.whisker (S.forgetMap hl)).map
  view := prod.snd

omit [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChainOrientation R.p R.k R.n R.E] [ChernAPI R.k] [NeZero l] in
lemma pier_valid (hl : (1 : ℕ∞) ≤ l) : (K.pier hl).Valid where
  rect := prod.isPullback ..
  cart := .action _

end Pontoon

namespace Basin

abbrev low := D.P.trans (S.forgetMap h.le)

abbrev sky := K.rudder.whisker D.low

def bill (ξ : K.rudder.gd.lineR) : (D.sky K).gd.lineR :=
  linePull (D.sky K).map D.price + K.rudder.lineWhisker D.low ξ

/-- Normalized return, when the bill belongs to the port. -/
def Return (ξ : K.rudder.gd.lineR) (cost : ℝ) : Prop :=
  ∀ ⦃n'⦄, n' = D.n + (K.payload.dim : ℤ) →
    D.bill K ξ ∈ Cup.port (D.sky K).gd →
      (S.rawDegree l).cup.app (D.sky K).gd (prod.fst ≫ D.p)
        (List.replicate (D.d + K.payload.dim) (D.bill K ξ)) (K.payload.swell n' D.y)
        / (D.d + K.payload.dim).factorial = cost

end Basin

variable [ChartedAPI R.k] [S.Veranda] [ChartChowAPI R.k] [PierAPI R]

open Payload

omit [ChainOrientation R.p R.k R.n R.E] [ChernAPI R.k] in
lemma Pontoon.water (hp : K.payload.Valid) (hl : (1 : ℕ∞) ≤ l) :
    (K.pier hl).water = K.payload.swell _ (bare.here S l).water := by
  have hv := K.pier_valid hl
  have facts := PierAPI.facts hv hp
  have cy := Veranda.atlas (S := S) l
  have := cy.good
  refine ECy.eval_id_injective facts.pqp ?_
  rw [facts.eval hv.rect, boxOp, Op.chain, Op.thenAs_eval _ _ _
    (facts.proper.bproper_of_target cy).rep]
  have len : S.overhead l + ((S.dim + K.payload.dim : ℕ) : ℤ) =
      (S.overhead l + S.dim) + K.payload.dim := by rw [Nat.cast_add, add_assoc]
  refine Eq.symm ((hp.eval_swell cy len (bare.here S l).water).trans ?_)
  rw [PierAPI.eval_here]

variable {K} {ξ : K.rudder.gd.lineR} {cost : ℝ} {B : S.Batan} {w : S.Panel → ℝ}

lemma Basin.Return.nominal [TileAPI R.k] (r : (B.basin h w).Return K ξ cost)
    (hp : K.payload.Valid) (tk : K.Tiles) (t : (S.gd l).Tiled) :
    (K.pier h.le).nominal ((K.pier h.le).hrz h.le w +
      K.rudder.lineWhisker (S.forgetMap h.le) ξ) = cost := by
  have e : (B.basin h w).bill K ξ = (K.pier h.le).hrz h.le w +
      K.rudder.lineWhisker (S.forgetMap h.le) ξ := by
    rw [Basin.bill, B.price]; rfl
  erw [← e, Pier.nominal, K.water hp]
  obtain ⟨t', b'⟩ := tk (S.forgetMap h.le) t (Veranda.tileBase l)
  exact r (show S.overhead l + ((S.dim + K.payload.dim : ℕ) : ℤ) =
    (S.overhead l + S.dim) + K.payload.dim by rw [Nat.cast_add, add_assoc]) (t'.mem_port b' _)

end Shape
end LatticeModifications.Wall
end OAI.NumberTheory.Langlands
