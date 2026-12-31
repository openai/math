module

public import OAI.NumberTheory.Langlands.Jensen.MarkW
public import OAI.NumberTheory.Langlands.JensenMarks
import OAI.CategoryTheory.Langlands.TailTensorLength
import OAI.NumberTheory.Langlands.BTEnergy
import OAI.NumberTheory.Langlands.BL.BLInterval
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Marked lattice families

Operations, in particular the shears needed for PP operations on clipped families.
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
  {x x' : K → BL X} {y : K → BL Y}

lemma MarkBL.signed (h : MarkBL U g x) (i : Side) : SignedBL U g i x :=
  fun a => (h a).signed i

lemma SignedBL.mark [NatTransferWorks.{u,v}] (h : SignedBL U g i x)
    (q : HarmOn U (fun z => rk (x z))) : MarkBL U g x := by
  intro a
  apply (h a).markOn
  simpa only [Row.rk_point] using q.const_mul a.row.dim⁻¹

lemma SignedBL.sup (h : SignedBL U g .pos x) (k : SignedBL U g .pos x') :
    SignedBL U g .pos (fun z => x z ⊔ x' z) := by
  intro a
  simpa only [← Row.point_sup] using (h a).sup (k a)

lemma SignedBL.inf (h : SignedBL U g .neg x) (k : SignedBL U g .neg x') :
    SignedBL U g .neg (fun z => x z ⊓ x' z) := by
  intro a
  simpa only [← Row.point_inf] using (h a).inf (k a)

section
omit [LMS.CompletionTheory.{u}]

omit [SemTensor C] [TailTensor C] in
lemma _root_.OAI.NumberTheory.Langlands.FB.Active.iso (a : Active X) (e : IsoA X Y) : Active Y := by
  obtain ⟨d,h,q⟩ := a
  exact ⟨d,h,fun w => ((evlen w).iso ((win 1).iso e)).symm.trans (q w)⟩

variable [Subsingleton (Eval C)]

omit [SemTensor C] [TailTensor C] in
lemma _root_.OAI.NumberTheory.Langlands.BL.subsingleton (h : ¬ Active X) : Subsingleton (BL X) :=
  BT.subsingleton_of_mass_eq_zero _ (BT.mass_nonneg.eq_of_not_lt (fun k => h (active_of_pos k))).symm

lemma _root_.OAI.NumberTheory.Langlands.len_unit_tensor (X Y : FB C) :
    len C (win 1 (X ⊗ₒ Y)) = len C (win 1 X) * len C (win 1 Y) := by
  refine eq_of_evlen fun e => ?_
  have h (A : C) : len C A = evlen e A :=
    eq_of_evlen (fun w => by rw [Subsingleton.elim w e])
  rw [win_tensor, evlen_win_tensor _ _ (killed_win ..), h, h]

lemma _root_.OAI.NumberTheory.Langlands.FB.Active.of_tensor (a : Active (X ⊗ₒ Y)) : Active X ∧ Active Y := by
  have h := a.pos
  rw [len_unit_tensor] at h
  exact ⟨active_of_pos (pos_of_mul_pos_left h ((len C).nonneg _)),
    active_of_pos (pos_of_mul_pos_right h ((len C).nonneg _))⟩

end

namespace MarkBL

lemma const (v : BL X) : MarkBL U g (fun _ => v) :=
  fun _ => .const _

lemma congr (h : MarkBL U g x) (hU : IsOpen U) (e : ∀ z, pt z ∈ U → x z = x' z) :
    MarkBL U g x' :=
  fun a => (h a).congr hU (fun z hz => by rw [e z hz])

lemma move [IsAlgClosed K] (h : MarkBL U g x) {d} (hd : HarmOn U d) :
    MarkBL U g (fun z => (x z).move (d z)) := by
  intro a
  simpa only [← Row.point_shift] using! (h a).shift hd

lemma act (h : MarkBL U g x) (e : IsoA X Y) :
    MarkBL U g (fun z => BF.act ((bd C).iso e) (x z)) := by
  intro b
  have a := b.iso e.symm
  let f : a.row.Iso b.row := ⟨e,rfl⟩
  simpa only [← Row.point_act] using (h a).act f

lemma tensor [Subsingleton (Eval C)] (h : MarkBL U g x) (k : MarkBL U g y) :
    MarkBL U g (fun z => (x z).tensor (y z)) := by
  intro c
  obtain ⟨a,b⟩ := c.of_tensor
  simpa only [← Row.point_tensor] using! (h a).mul (k b)

end MarkBL

namespace SignedBL

lemma const (v : BL X) : SignedBL U g i (fun _ => v) :=
  fun _ => .const _

lemma congr (h : SignedBL U g i x) (hU : IsOpen U) (e : ∀ z, pt z ∈ U → x z = x' z) :
    SignedBL U g i x' :=
  fun a => (h a).congr hU (fun z hz => by rw [e z hz])

lemma move [IsAlgClosed K] (h : SignedBL U g i x) {d} (hd : HarmOn U d) :
    SignedBL U g i (fun z => (x z).move (d z)) := by
  intro a
  simpa only [← Row.point_shift] using! (h a).shift hd

lemma act (h : SignedBL U g i x) (e : IsoA X Y) :
    SignedBL U g i (fun z => BF.act ((bd C).iso e) (x z)) := by
  intro b
  have a := b.iso e.symm
  let f : a.row.Iso b.row := ⟨e,rfl⟩
  simpa only [← Row.point_act] using (h a).act f

lemma tensor [Subsingleton (Eval C)] (h : SignedBL U g i x) (k : SignedBL U g i y) :
    SignedBL U g i (fun z => (x z).tensor (y z)) := by
  intro c
  obtain ⟨a,b⟩ := c.of_tensor
  simpa only [← Row.point_tensor] using! (h a).mul (k b)

end SignedBL

namespace SignedBL

lemma sum (h : SignedBL U g i x) (k : SignedBL U g i y) (a : Active X) (b : Active Y) :
    SignedBL U g i (fun z => (x z).sum (y z)) := by
  intro c
  have m : a.row.Same b.row := by rfl
  simpa only [← Row.point_sum] using! (h a).sum m (k b)

lemma of_sum (h : SignedBL U g i (fun z => (x z).sum (y z))) (a : Active X) (b : Active Y) :
    SignedBL U g i x ∧ SignedBL U g i y := by
  have m : a.row.Same b.row := by rfl
  have p : SignedOn (system C) U g i
      (fun z => (system C).sum m (a.row.point (x z)) (b.row.point (y z))) := by
    simpa only [← Row.point_sum] using! h m.sum.active
  exact ⟨fun _ => p.of_sum.1, fun _ => p.of_sum.2⟩

open BF
variable [Subsingleton (Eval C)]

lemma push (h : SignedBL U g .pos x) (k : SignedBL U g .pos y) (f : Mor X Y) :
    SignedBL U g .pos (fun z => BF.push ((bd C).map f) (x z) (y z)) := by
  intro b
  by_cases a : Active X
  · have w := h.sum k a b
    have v := (w.act (bip.shear f)).sup w
    simp only [bd_shear, BL.sup_shear] at v
    exact (v.of_sum a b).2 b
  · have := BL.subsingleton a
    have w (f : Mor (bd C X) (bd C Y)) (x : BL X) (y : BL Y) : BF.push f x y = y :=
      le_antisymm ((push_le f).mpr ⟨((le_pull f).mp (Subsingleton.elim x (BF.pull f x y)).le).2, le_rfl⟩)
        (le_push ..)
    simpa only [w] using k b

lemma pull (h : SignedBL U g .neg x) (k : SignedBL U g .neg y) (f : Mor X Y) :
    SignedBL U g .neg (fun z => BF.pull ((bd C).map f) (x z) (y z)) := by
  intro a
  by_cases b : Active Y
  · have w := h.sum k a b
    have v := (w.act (bip.shear f).symm).inf w
    rw [show (bd C).iso (bip.shear f).symm = ((bd C).iso (bip.shear f)).symm from rfl] at v
    simp only [bd_shear, BL.inf_shear] at v
    exact (v.of_sum a b).1 a
  · have := BL.subsingleton b
    have w (f : Mor (bd C X) (bd C Y)) (x : BL X) (y : BL Y) : BF.pull f x y = x :=
      le_antisymm (pull_le ..)
        ((le_pull f).mpr ⟨le_rfl, ((push_le f).mp (Subsingleton.elim (BF.push f x y) y).le).1⟩)
    simpa only [w] using h a

end SignedBL

variable [Subsingleton (Eval C)]

omit [LMS.CompletionTheory.{u}] [SemTensor C] [TailTensor C]
  [NontriviallyNormedField K] [IsUltrametricDist K] in
private lemma isconst (a : ¬ Active X) (x : K → BL X) :
    x = fun _ => BL.base X := by
  have := BL.subsingleton a
  exact Subsingleton.elim _ _

lemma SignedBL.cont_rank (h : SignedBL U g i x) {z} (hz : pt z ∈ U) :
    ContinuousAt (fun w => rk (x w)) z := by
  by_cases a : Active X
  · simpa only [Row.rk_point, mul_inv_cancel_left₀ a.row.dim_ne_zero] using
      ((h a).reg.rank.cont z hz).const_mul a.row.dim
  · rw [isconst a x]
    exact continuousAt_const

variable [IsAlgClosed K] [CompleteSpace K]

lemma MarkBL.rank (h : MarkBL U g x) (hU : IsOpen U) (hg : On (system C) U g) :
    HarmOn U (fun z => rk (x z)) := by
  by_cases a : Active X
  · simpa only [Row.rk_point, mul_inv_cancel_left₀ a.row.dim_ne_zero] using
      ((h a).rank hU hg).const_mul a.row.dim
  · rw [isconst a x]
    exact harmOn_const _

variable [NatTransferWorks.{u,v}]

lemma SignedBL.rank (h : SignedBL U g .pos x) (hU : IsOpen U) (hg : On (system C) U g) :
    WPSHOn U (fun z => rk (x z)) := by
  by_cases a : Active X
  · simpa only [Row.rk_point, mul_inv_cancel_left₀ a.row.dim_ne_zero] using
      ((h a).rank hU hg).const_mul a.row.dim_pos.le
  · rw [isconst a x]
    exact wpshOn_const _

lemma SignedBL.neg_rank (h : SignedBL U g .neg x) (hU : IsOpen U) (hg : On (system C) U g) :
    WPSHOn U (fun z => -rk (x z)) := by
  by_cases a : Active X
  · simpa only [mul_neg, Row.rk_point, mul_inv_cancel_left₀ a.row.dim_ne_zero] using
      ((h a).neg_rank hU hg).const_mul a.row.dim_pos.le
  · rw [isconst a x]
    exact wpshOn_const _


lemma SignedBL.gap (h : SignedBL U g .pos x) (k : SignedBL U g .neg x')
    (hU : IsOpen U) (hg : On (system C) U g) :
    WPSHOn U (fun z => gap (x z) (x' z)) := by
  by_cases a : Active X
  · simpa only [Row.gap_point, mul_inv_cancel_left₀ a.row.dim_ne_zero] using
      ((h a).gap (k a) hU hg).const_mul a.row.dim_pos.le
  · rw [isconst a x, isconst a x']
    exact wpshOn_const _

end OAI.NumberTheory.Langlands.Jensen
