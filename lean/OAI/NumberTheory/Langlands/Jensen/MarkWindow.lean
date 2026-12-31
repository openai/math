module

public import OAI.NumberTheory.Langlands.MarkBL
public import OAI.NumberTheory.Langlands.BL.BLIntervalTensor
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Marked window families

Operations even with variable width. Use this when composing marked graph
families through positive primitive recipes. After each one-sided operation
there is the option of recovering two-sided marking from rank harmonicity.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Jensen

open CategoryTheory.Langlands

open scoped Ac
open Rack FB BLine

universe u v
variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K]
  {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{u}]
  {U : Set (BLine K)} {g : Gens (system C) K} {i : Side}
  {X Y : FB C}
  {d : K → ℝ} {x x' : ∀ z, Sb (win (d z) X)} {y : ∀ z, Sb (win (d z) Y)}

omit [LMS.CompletionTheory.{u}] in
lemma Height.const {d : ℝ} (hd : 0 ≤ d) : Height U (fun _ => d) :=
  ⟨harmOn_const _,fun _ _ => hd⟩

lemma MarkW.bl (h : MarkW U g x) :
    MarkBL U g (fun z => BL.ofSb (x z)) := h

lemma MarkW.congr (h : MarkW U g x) (hU : IsOpen U) (e : ∀ z, pt z ∈ U → x z = x' z) :
    MarkW U g x' :=
  h.bl.congr hU fun z hz => congrArg _ (e z hz)

lemma MarkW.const {d : ℝ} (x : Sb (win d X)) : MarkW U g (d := fun _ => d) (fun _ => x) :=
  MarkBL.const _

lemma MarkW.top : MarkW U g (fun z => (⊤ : Sb (win (d z) X))) := by
  unfold MarkW
  simp only [BL.ofSb_top]
  exact .const _

lemma MarkW.signed (h : MarkW U g x) (i : Side) :
    SignedW U g i x := h.bl.signed _

namespace SignedW

lemma bl (h : SignedW U g i x) :
    SignedBL U g i (fun z => BL.ofSb (x z)) := h

lemma congr (h : SignedW U g i x) (hU : IsOpen U) (e : ∀ z, pt z ∈ U → x z = x' z) :
    SignedW U g i x' :=
  h.bl.congr hU fun z hz => congrArg _ (e z hz)

lemma sup (h : SignedW U g .pos x) (k : SignedW U g .pos x') (hU : IsOpen U)
    (hd : Height U d) : SignedW U g .pos (fun z => x z ⊔ x' z) :=
  (h.bl.sup k.bl).congr hU fun z hz => (BL.ofSb_sup (hd.nonneg z hz) ..).symm

lemma inf (h : SignedW U g .neg x) (k : SignedW U g .neg x') (hU : IsOpen U)
    (hd : Height U d) : SignedW U g .neg (fun z => x z ⊓ x' z) :=
  (h.bl.inf k.bl).congr hU fun z hz => (BL.ofSb_inf (hd.nonneg z hz) ..).symm

variable [Subsingleton (Eval C)]

lemma push [IsAlgClosed K] (h : SignedW U g .pos x) (f : Mor X Y) (hU : IsOpen U)
    (hd : Height U d) :
    SignedW U g .pos (fun z => ((win (d z)).map f).push (x z)) :=
  (h.bl.push ((SignedBL.const (BL.base Y)).move hd.harm.neg) f).congr hU
    fun z hz => (BL.ofSb_push (hd.nonneg z hz) f _).symm

lemma pull (h : SignedW U g .neg y) (f : Mor X Y) :
    SignedW U g .neg (fun z => ((win (d z)).map f).pull (y z)) := by
  unfold SignedW
  simpa only [BL.ofSb_pull] using (SignedBL.const (BL.base X)).pull h.bl f

end SignedW

open Filter

omit [LocalCore C] [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{u}] in
private lemma rk_corr (x : ∀ z, Sb (win (d z) X)) (hU : IsOpen U) (hd : Height U d)
    (w) (hw : w ∈ U) :
    (fun z => rk (BL.ofSb (x z)) + len C (win 1 X) * d z) =ᶠ[w.cn] (fun z => rk (x z)) := by
  filter_upwards [(tendsto_pt_cn w).eventually (hU.eventually_mem hw)] with z hz
  rw [BL.rk_ofSb (hd.nonneg z hz), sub_add_cancel]

lemma SignedW.mark [NatTransferWorks.{u,v}] (h : SignedW U g i x) (hU : IsOpen U)
    (hd : Height U d) (q : HarmOn U (fun z => rk (x z))) : MarkW U g x := by
  apply h.bl.mark
  exact (q.sub (hd.harm.const_mul (len C (win 1 X)))).congr fun w hw =>
    (rk_corr x hU hd w hw).symm.mono fun _ e => sub_eq_iff_eq_add.mpr e

lemma MarkW.of_signed [NatTransferWorks.{u,v}] (p : SignedW U g .pos x) (n : SignedW U g .neg x) :
    MarkW U g x :=
  fun a => .of_signed (p a) (n a)

variable [Subsingleton (Eval C)]

lemma MarkW.tensor_top (h : MarkW U g x) (Y : FB C) (hU : IsOpen U) (hd : Height U d) :
    MarkW (X := X ⊗ₒ Y) (d := d) U g (fun z => (x z).tensor (⊤ : Sb (win (d z) Y))) :=
  (h.bl.tensor (.const (BL.base Y))).congr hU fun z hz =>
    (BL.ofSb_tensor_top (hd.nonneg z hz) (x z) Y).symm

lemma MarkW.top_tensor (h : MarkW U g y) (X : FB C) (hU : IsOpen U) (hd : Height U d) :
    MarkW (X := X ⊗ₒ Y) (d := d) U g (fun z => (⊤ : Sb (win (d z) X)).tensor (y z)) :=
  ((MarkBL.const (BL.base X)).tensor h.bl).congr hU fun z hz =>
    (BL.ofSb_top_tensor (hd.nonneg z hz) X (y z)).symm

variable [IsAlgClosed K]

lemma MarkW.push_iso [NatTransferWorks.{u,v}] (h : MarkW U g x) (e : IsoA X Y)
    (hU : IsOpen U) (hd : Height U d) :
    MarkW U g (fun z => ((win (d z)).map e.hom).push (x z)) :=
  .of_signed ((h.signed _).push e.hom hU hd)
    (((h.signed _).pull e.inv).congr hU fun z _ => (((win (d z)).iso e).push_eq_pull _).symm)

lemma SignedW.cont_rank (h : SignedW U g i x) (hU : IsOpen U) (hd : Height U d)
    {z} (hz : pt z ∈ U) : ContinuousAt (fun w => rk (x w)) z :=
  ((h.bl.cont_rank hz).add ((hd.harm.const_mul _).regOn.cont z hz)).congr
    (by simpa only [cn_pt] using! rk_corr x hU hd _ hz)

variable [CompleteSpace K]

lemma MarkW.rank (h : MarkW U g x) (hU : IsOpen U) (hg : On (system C) U g) (hd : Height U d) :
    HarmOn U (fun z => rk (x z)) :=
  ((h.bl.rank hU hg).add (hd.harm.const_mul _)).congr (rk_corr x hU hd)

variable [NatTransferWorks.{u,v}]

lemma SignedW.rank (h : SignedW U g .pos x) (hU : IsOpen U) (hg : On (system C) U g)
    (hd : Height U d) : WPSHOn U (fun z => rk (x z)) :=
  ((h.bl.rank hU hg).add (hd.harm.const_mul _).wpshOn).congr (rk_corr x hU hd)

end OAI.NumberTheory.Langlands.Jensen
