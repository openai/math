module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Fire
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.LayerAdjustment
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.LovaszMajorant

/-!
# The support function for a modification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

variable (x : L.Cut X i)

omit [Kit] [B.Valid] [House T] [c.Valid] in
private abbrev mInv (X : Shape c.sky) : NNReal := ⟨X.mass⁻¹, inv_nonneg.mpr X.mass_nonneg⟩

private def pressure : Degree (Spot c b i) :=
  mInv X • L.mark X.side x

private theorem hn_pressure : (L.pressure x).hn = (L.fire x).toScore :=
  Degree.hn_smul ..

private theorem pressure_eq (h : 0 < X.mass) (d : Spot c b i) :
    L.pressure x d =
      (mInv X • L.tab X.side i) d + ↑(rk (x ⊓ L.spatter X d)) := by
  rw [pressure,Degree.smul_apply,Degree.smul_apply,mark_eq]
  refine (EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (mInv X).2)
    (EReal.coe_ne_top _) _ _).trans ?_
  rw [← EReal.coe_mul]
  change _ + (↑(X.mass⁻¹ * (X.mass * _)) : EReal) = _
  rw [inv_mul_cancel_left₀ h.ne']
  rfl

private theorem pressure_lovasz (h : 0 < X.mass) (Z : (field c b).Flag i) :
    (L.pressure x).lovasz Z = ↑((Score2.ind x).pair ((L.reduce X).flag Z)) +
      ↑(X.mass⁻¹ : ℝ) * (L.tab X.side i).lovasz Z := by
  have p : Z.ByLayer (fun d => rk (x ⊓ L.spatter X d))
      ((Score2.ind x).pair ((L.reduce X).flag Z)) := by
    have t : L.spatter X (⊤ : Spot c b i) = ⊤ := (L.reduce X).cut_top i
    rw [Score.pair_comm]
    simp only [Score.ByLayer,t,inf_top_eq]
    exact Score.pair_ind_by_layer ((L.reduce X).flag Z).l2.l1 x
  rw [p.lovasz (L.pressure_eq x h), Degree.lovasz_smul, add_comm]
  rfl

theorem debit (Z : (field c b).Flag i) (r : ℝ) :
    ↑r * (L.toll s).pay Z = -(↑r * (L.tab s i).lovasz Z) := by
  change ↑r * -(L.tab s i).lovasz Z = _
  rw [mul_comm,EReal.neg_mul,mul_comm]

theorem support (h : 0 < X.mass) (Z : (field c b).Flag i) :
    (↑((Score2.ind x).pair ((L.reduce X).flag Z)) : EReal) ≤
      ↑((L.fire x).pair Z) + ↑(X.mass⁻¹ : ℝ) * (L.toll X.side).pay Z := by
  rw [debit, ← sub_eq_add_neg,
    EReal.le_sub_iff_add_le (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)),
    ← L.pressure_lovasz x h, ← hn_pressure]
  exact Degree.lovasz_le_pair _ (by rw [hn_pressure]; exact (L.fire x).l2) Z.l2

theorem support_eq (h : 0 < X.mass) :
    (↑((Score2.ind x).pair ((L.reduce X).flag (L.fire x))) : EReal) =
      ↑((L.fire x).pair (L.fire x)) + ↑(X.mass⁻¹ : ℝ) * (L.toll X.side).pay (L.fire x) := by
  apply le_antisymm (L.support x h _)
  rw [debit, ← sub_eq_add_neg,
    EReal.sub_le_iff_le_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)),
    ← L.pressure_lovasz x h, ← hn_pressure]
  exact (Degree.lovasz_hn _ (by rw [hn_pressure]; exact (L.fire x).l2)).ge

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
