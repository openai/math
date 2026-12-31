module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Roll

/-! Motif associated to comparison data. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Drum
open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} [Coherent B.R] {s : Spin} {H : HB B.R s.A}

def root (u : s.posn) := Motif.root (fun i => (u i).val)

variable (D : Drum B.R s)
abbrev page (H : HB B.R s.A) := (s.surf H).tensor D.pair

variable (pos : 0 < (s.A : ℝ)) (h : H.Law)

def motif : Motif (D.page H) (Fin s.d) :=
  Blend.bud (HB.stack pos h _) D.pair (fun u i => (u i).val) D.K

lemma width (i) : (D.motif pos h).width i = s.A := HB.width pos h _ i

lemma rolls : (D.motif pos h).Rolls := (HB.stack_roll pos h _).blend _ _

lemma span (u t) :
    (D.motif pos h).span (root u) t =
    ⨆ a, ⨆ (w : Fin s.d → ℝ), ⨆ (_ : ∀ j, 0 ≤ w j), ⨆ (_ : ∑ j, w j < t),
      (s.tile H (a*u) w).tensor (D.K a) := by
  refine (Blend.formula ..).trans ?_
  simp only [HB.shape]
  rfl

lemma span_one (t) :
    (D.motif pos h).span (Motif.root 1) t = D.tide H t := by
  simpa only [mul_one] using! span D pos h 1 t

variable {D}
lemma shifted (good : D.Good H) (u t) :
    (D.motif pos h).span (root u) t =
    (aid _ ⊗ₐ D.act u⁻¹).push (D.tide H t) := by
  simp only [span,tide,push_iSup,Sb.push_tensor,Mor.aid_push,K, ←Mor.seq_push, good.acts]
  conv_rhs => rw [← (Equiv.mulRight u).surjective.iSup_comp]
  refine iSup_congr (fun a => ?_)
  simp only [Equiv.coe_mulRight,mul_inv_cancel_right]

variable (D)
variable [∀ v : B.R.Place, v.canSpec.Good]
  (l : HB.Local B H)
  {G : Type} [Fintype G] {S : SectorRay B G}

include l
lemma motif_seam [NeutralTensor B.R]
    (tw : ∀ x, H.Translation S x) (good : D.Good H) (c) :
    Seam S (D.page H) ((s.shelf H S c).tensor D.pair) (.refl _)
      (D.motif pos h).toRack c :=
  HB.seam_aux pos h l tw _ c D.pair (good.word.tensor good.watch)

lemma woven [NeutralTensor B.R] [B.Regular] [B.R.Excess] [B.R.Complete] [B.R.IsDense]
    (tw : ∀ x, H.Translation S x)
    {X : B.R.Bundle} {v : Loom X.gen (Fin s.d)} (k : Armed X v) :
    (D.motif pos h).Woven v :=
  Blend.woven _ _ _ _ _ (fun _ =>
    match_of k ((HB.seams pos h l tw _ 0).tuned.twist _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Drum
