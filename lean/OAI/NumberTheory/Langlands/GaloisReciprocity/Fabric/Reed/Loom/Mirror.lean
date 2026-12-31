module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Fire
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Tumble
import OAI.NumberTheory.Langlands.Degree.HNAlgebra

/-!
# The activation cut in the arithmetic mirror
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

abbrev mirror (d : Spot c b i) := (L.r s).M.cut (raw d)

theorem mirror_le {d e : Spot c b i} :
    L.mirror s d ≤ L.mirror s e ↔ e ≤ d :=
  (L.r s).M.emb.app_le_app

theorem mirror_inj : Function.Injective (L.mirror (i := i) s) :=
  fun _ _ h => le_antisymm ((L.mirror_le s).mp h.ge) ((L.mirror_le s).mp h.le)

theorem rk_mirror (d : Spot c b i) : rk (L.mirror s d) = 1 - rk d := by
  rw [mirror,rk_pred,rk_raw]

theorem tint_act (j : Bool) {w : T.Z} (hw : TimeGroup.map c.q.proj w = 1)
    (d : (duo T).pred (b.spark i)) :
    L.tint s x (T.actAt j w d) = L.tint s x d := by
  rw [tint_eq,tint_eq,(L.r s).cost_act (L.pair s x).refl hw,
    book_apply,book_apply,T.actAt_eq,T.d_act,(over_here hw j).scale,EReal.coe_one,one_mul]

theorem mirror_gt (t : ℝ) :
    ∃ d, L.mirror s d = (L.facet s x).bundle.degree.hn.gt t := by
  let D := (L.facet s x).bundle.degree
  obtain ⟨p,hp⟩ := @Fledged.gt B _ T A _ _ inferInstance _ _ _ (L.ready s x) t
  have mem : (board c).mem p := by
    apply (mem_board c).mpr
    intro j w hw
    have kr := (T.actAt j w).rk_app p
    have op : D.IsOpt t ((L.r s).M.cut (T.actAt j w p)) := by
      have e : D ((L.r s).M.cut (T.actAt j w p)) = D ((L.r s).M.cut p) :=
        L.tint_act s x j hw p
      rw [Degree.IsOpt,Degree.net,e,rk_pred,kr,← (L.r s).rk_pred p,hp]
      exact D.opt_hn_gt t
    refine (eq_of_le_of_rk_ge ((L.r s).M.emb.app_le_app.mp ?_) kr.le).symm
    change (L.r s).M.cut p ≤ _
    rw [hp]
    exact op.hn_gt_le
  exact ⟨OrderDual.toDual ⟨p,mem⟩,hp⟩

theorem net_mirror (t : ℝ) (d : Spot c b i) :
    (L.mark s x).net t d =
      (L.facet s x).bundle.degree.net (-t) (L.mirror s d) + ↑((L.facet s x).colen - t) := by
  rw [Degree.net,Degree.net,mark_apply,rk_mirror,sub_eq_add_neg,
    sub_eq_add_neg ((L.facet s x).bundle.degree _), ← EReal.coe_neg, ← EReal.coe_neg,
    add_assoc, add_assoc, ← EReal.coe_add, ← EReal.coe_add]
  refine congrArg (fun (r : ℝ) => L.tint s x (raw d) + ↑r) ?_
  ring

theorem opt_mark (t : ℝ) (d : Spot c b i) :
    (L.mark s x).IsOpt t d ↔
      (L.facet s x).bundle.degree.IsOpt (-t) (L.mirror s d) := by
  rw [Degree.isOpt_iff_forall_le,Degree.isOpt_iff_forall_le]
  simp only [net_mirror,(EReal.addLECancellable_coe _).add_le_add_iff_right]
  refine ⟨fun h p => ?_,fun h _ => h _⟩
  obtain ⟨e,he⟩ := L.mirror_gt s x (-t)
  refine le_trans ?_ (h e)
  rw [he]
  exact (Degree.isOpt_iff_forall_le ..).mp (Degree.opt_hn_gt ..) _

theorem mirror_mark (t : ℝ) :
    L.mirror s ((L.mark s x).hn.ge t) = (L.facet s x).bundle.degree.hn.gt (-t) := by
  apply le_antisymm
  · obtain ⟨d,hd⟩ := L.mirror_gt s x (-t)
    rw [← hd, mirror_le]
    apply Degree.IsOpt.le_hn_ge
    rw [opt_mark,hd]
    exact Degree.opt_hn_gt ..
  · exact ((L.opt_mark s x t _).mp (Degree.opt_hn_ge ..)).hn_gt_le

theorem mirror_flash (t : ℝ) :
    L.mirror X.side ((L.flash x).ge t) = (L.facet X.side x).bundle.degree.hn.gt (-t) :=
  L.mirror_mark X.side x t

theorem win_flash (t : ℝ) :
    (L.r X.side).Win (L.facet X.side x) t (raw ((L.flash x).ge t)) :=
  (L.opt_mark X.side x _ _).mp (Degree.opt_hn_ge ..)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
