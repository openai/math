module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Toll
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Spatter

/-!
# Board degree bearing an imprint
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

open Arith Bundle Panel

/-- Primal product book with a modification. -/
def tint (x : L.Cut X i) :=
  (L.r s).pullback _ (L.facet s x).bundle.degree

def mark (x : L.Cut X i) : Degree (Spot c b i) :=
  coin c b (L.tint s x)

theorem tint_apply (x : L.Cut X i) (p : (duo T).pred (b.spark i)) :
    L.tint s x p = (L.facet s x).bundle.degree ((L.r s).M.cut p) := rfl

theorem tint_eq (x : L.Cut X i) (p : (duo T).pred (b.spark i)) :
    L.tint s x p = (L.r s).book _ p - ↑((L.facet s x).cost ((L.r s).M.cut p)) :=
  (L.ready s x).bound.d_bundle _

theorem tint_total (x : L.Cut X i) :
    (L.tint s x).total = -(L.facet s x).colen := by
  have k : (L.r s).M.cut (⊤ : (duo T).pred (b.spark i)) = ⊤ := (L.r s).e.cut_top
  rw [Degree.total, tint_eq, book_top, k, (L.ready s x).bound.cost_top,
    zero_sub, ← EReal.coe_neg,EReal.toReal_coe]

theorem mark_apply (x : L.Cut X i) (d : Spot c b i) :
    L.mark s x d = L.tint s x (raw d) + ↑(L.facet s x).colen := by
  rw [mark, coin_apply, tint_total, neg_neg]

theorem cost_raw (x : L.Cut X i) (d : Spot c b i) :
    (L.facet s x).cost ((L.r s).M.cut (raw d)) =
      gap (L.facet s (L.spatter X d)) (L.facet s x) := by
  rw [facet_spatter]
  exact ((L.r s).L.bound_slot _ _).cost_eq (L.fits s x).le _

theorem back_cost (x : L.Cut X i) (d : Spot c b i) :
    (L.facet X.side x).colen - (L.facet X.side x).cost ((L.r X.side).M.cut (raw d)) =
      X.mass * rk (x ⊓ L.spatter X d) := by
  rw [cost_raw,facet_gap,gap,colen_rk]
  ring

theorem mark_eq (x : L.Cut X i) (d : Spot c b i) :
    L.mark X.side x d =
      L.tab X.side i d + ↑(X.mass * rk (x ⊓ L.spatter X d) : ℝ) := by
  rw [mark_apply,tint_eq,tab_apply,← back_cost,sub_eq_add_neg,← EReal.coe_neg,
    add_assoc,← EReal.coe_add,neg_add_eq_sub]

theorem mark_top (x : L.Cut X i) :
    L.mark s x ⊤ = ↑(L.facet s x).colen := by
  rw [mark_apply, raw_top, Degree.bot, zero_add]

theorem mark_into (m : Y.Starts X) (y : L.Cut Y i) :
    L.mark s (L.base.into m y) = L.mark s y := by
  unfold mark tint
  rw [facet_into]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
