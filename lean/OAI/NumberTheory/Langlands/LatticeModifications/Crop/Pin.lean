module

public import OAI.NumberTheory.Langlands.CellCoord
public import OAI.NumberTheory.Langlands.CellOps
public import OAI.NumberTheory.Langlands.Jensen.MarkOn
public import OAI.NumberTheory.Langlands.Rack.Side.SideOps
import OAI.NumberTheory.Langlands.Jensen.CellMarks
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Projecting onto a piece

A pin cuts out a row using generic maps that are integral in both
directions at the origin. Use the quotient for the positive side;
the restriction for the negative side.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands Geometry.Langlands

open FB Rack EBT
open scoped Ac

variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

def skin {A : Row (FB C)} (x : system C A) : CForm (gen C A.obj) :=
  (A.asCell x).val

variable {A B : Row (FB C)}

lemma skin_le {x y : system C A} : skin x ≤ skin y ↔ x ≤ y :=
  Cell.val_le.trans A.asCell_le

lemma skin_injective : Function.Injective (skin (A := A)) :=
  fun _ _ h => le_antisymm (skin_le.mp h.le) (skin_le.mp h.ge)

lemma skin_0 (A : Row (FB C)) :
    skin (0 : system C A) = Finish.mk (LForm.base A.obj) := by
  rw [skin,A.asCell_zero]; rfl

lemma skin_mul (x : system C A) (y : system C B) :
    skin ((system C).mul x y) = CForm.tensor (skin x) (skin y) :=
  Row.val_asCell_mul ..

lemma skin_shift (x : system C A) (t : ℝ) :
    skin (shift x t) = eshift (skin x) t := by
  unfold skin; rw [A.asCell_shift]; rfl

lemma skin_sup (x y : system C A) : skin (x ⊔ y) = skin x ⊔ skin y := by
  unfold skin; rw [A.asCell_sup]; rfl

lemma skin_inf (x y : system C A) : skin (x ⊓ y) = skin x ⊓ skin y := by
  unfold skin; rw [A.asCell_inf]; rfl

lemma egap_skin (x y : system C A) :
    egap (skin x) (skin y) = ENNReal.ofReal (A.dim * gap x y) := by
  rw [skin,skin,Cell.egap_val,A.gap_asCell]

/-- Pin onto a nonempty piece. -/
structure Pin (A B : Row (FB C)) where
  i : Mor (gen C B.obj) (gen C A.obj)
  p : Mor (gen C A.obj) (gen C B.obj)
  left : i ≫ₐ p = aid _
  pin : (skin (0 : system C B)).Integral (skin (0 : system C A)) i
  pout : (skin (0 : system C A)).Integral (skin (0 : system C B)) p


namespace Pin

variable (r : Pin A B)

lemma monic : r.i.Monic :=
  Mor.Monic.of_seq (g := r.p) (by rw [r.left]; exact (IsoA.refl _).hom_monic)

lemma epic : r.p.Epic :=
  Mor.Epic.of_seq (f := r.i) (by rw [r.left]; exact (IsoA.refl _).hom_epic)

lemma sand (x : CForm (gen C A.obj)) :
    CForm.restrict r.monic x ≤ CForm.project r.epic x :=
  (CForm.integral_aid ..).mp <| r.left ▸
    (CForm.integral_restrict_self r.monic _).seq (CForm.integral_project_self r.epic _)

lemma rest_0 :
    CForm.restrict r.monic (skin (0 : system C A)) = skin (0 : system C B) :=
  le_antisymm ((r.sand _).trans ((CForm.project_le _).mpr r.pout))
    ((CForm.le_restrict _).mpr r.pin)

lemma proj_0 :
    CForm.project r.epic (skin (0 : system C A)) = skin (0 : system C B) :=
  le_antisymm ((CForm.project_le _).mpr r.pout) ((r.rest_0.ge).trans (r.sand _))

lemma proj_same : Same (Finish.mk ((LForm.base A.obj).project r.epic))
    (Finish.mk (LForm.base B.obj)) := by
  rw [← CForm.project_mk, ← skin_0 A, ← skin_0 B, proj_0]

lemma rest_same : Same (Finish.mk ((LForm.base A.obj).restrict r.monic))
    (Finish.mk (LForm.base B.obj)) := by
  rw [← CForm.restrict_mk, ← skin_0 A, ← skin_0 B, rest_0]

def crop : Side → system C A → system C B
  | .pos, x => B.asCell.symm (Cell.rebase r.proj_same
      (LForm.Cell.project r.epic (A.asCell x)))
  | .neg, x => B.asCell.symm (Cell.rebase r.rest_same
      (LForm.Cell.restrict r.monic (A.asCell x)))

lemma skin_pos (x : system C A) : skin (r.crop .pos x) = CForm.project r.epic (skin x) := by
  rw [crop,skin,Homeomorph.apply_symm_apply]
  rfl

lemma skin_neg (x : system C A) : skin (r.crop .neg x) = CForm.restrict r.monic (skin x) := by
  rw [crop,skin,Homeomorph.apply_symm_apply]
  rfl

lemma crop_0 (s) : r.crop s 0 = 0 :=
  skin_injective (by cases s <;> simp [skin_pos,skin_neg,rest_0,proj_0])

lemma gap_crop (s) (x y : system C A) :
    B.dim * gap (r.crop s x) (r.crop s y) ≤ A.dim * gap x y := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg A.dim_pos.le (gap_nonneg _ _)), ← egap_skin, ← egap_skin]
  cases s
  · rw [skin_pos,skin_pos]; exact CForm.egap_project ..
  · rw [skin_neg,skin_neg]; exact CForm.egap_restrict ..

lemma crop_shift (s) (x : system C A) (t : ℝ) :
    r.crop s (shift x t) = shift (r.crop s x) t :=
  skin_injective (by cases s <;>
    simp [skin_pos,skin_neg,skin_shift,CForm.project_eshift,CForm.restrict_eshift])

lemma crop_sup (x y : system C A) : r.crop .pos (x ⊔ y) = r.crop .pos x ⊔ r.crop .pos y :=
  skin_injective (by simp [skin_pos,skin_sup,CForm.project_sup])

lemma crop_inf (x y : system C A) : r.crop .neg (x ⊓ y) = r.crop .neg x ⊓ r.crop .neg y :=
  skin_injective (by simp [skin_neg,skin_inf,CForm.restrict_inf])

lemma mono (s) : Monotone (r.crop s) := by
  intro x y h
  cases s
  · rw [← sup_eq_right, ← crop_sup, sup_eq_right.mpr h]
  · rw [← inf_eq_left, ← crop_inf, inf_eq_left.mpr h]

lemma bends (s : Side) (x y : system C A) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    s.LE (r.crop s (interp x y t)) (interp (r.crop s x) (r.crop s y) t) := by
  let := BTMetric.rankCC (system C A)
  let := BTMetric.rankCC (system C B)
  cases s
  · apply (BT.isGLB_interp (r.crop .pos x) (r.crop .pos y) ht.1 ht.2).2
    rintro _ ⟨z,rfl⟩
    simpa only [crop_sup,crop_shift] using
      r.mono .pos ((BT.isGLB_interp x y ht.1 ht.2).1 (Set.mem_range_self z))
  · apply (BT.isLUB_interp (r.crop .neg x) (r.crop .neg y) ht.1 ht.2).2
    rintro _ ⟨z,rfl⟩
    simpa only [crop_inf,crop_shift] using
      r.mono .neg ((BT.isLUB_interp x y ht.1 ht.2).1 (Set.mem_range_self z))

lemma signed [Subsingleton (Eval C)]
    {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {U : Set (BLine K)} {g : Gens (system C) K} {s : Side} {f : K → system C A}
    (h : Jensen.SignedOn (system C) U g s f) :
    Jensen.SignedOn (system C) U g s (fun x => r.crop s (f x)) := by
  apply Jensen.cellSignedOn_asCell.mp
  cases s
  · simpa only [crop,Homeomorph.apply_symm_apply] using
      (h.asCell.project r.epic).rebase r.proj_same
  · simpa only [crop,Homeomorph.apply_symm_apply] using
      (h.asCell.restrict r.monic).rebase r.rest_same

lemma sandwich (x : system C A) :
    r.crop .neg x ≤ r.crop .pos x := by
  rw [← skin_le,skin_neg,skin_pos]; exact r.sand _

lemma sandwiched {x y : system C A} (h : (skin x).Integral (skin y) (r.p ≫ₐ r.i)) :
    r.crop .pos x ≤ r.crop .neg y := by
  rw [← skin_le,skin_pos,skin_neg,CForm.project_le,CForm.integral_restrict]; exact h

def withRight (D : Row (FB C)) : Pin (A * D) (B * D) where
  i := (tRight (gen C D.obj)).map r.i
  p := (tRight (gen C D.obj)).map r.p
  left := by
    change (tRight (gen C D.obj)).map r.i ≫ₐ (tRight (gen C D.obj)).map r.p = aid _
    rw [← AF.map_seq,r.left,AF.map_aid]
  pin := by
    rw [← (system C).mul_zero_zero B D, ← (system C).mul_zero_zero A D,
      skin_mul, skin_mul]
    exact r.pin.tensor ((CForm.integral_aid ..).mpr le_rfl)
  pout := by
    rw [← (system C).mul_zero_zero A D, ← (system C).mul_zero_zero B D,
      skin_mul, skin_mul]
    exact r.pout.tensor ((CForm.integral_aid ..).mpr le_rfl)

lemma crop_mul (D : Row (FB C)) (s) (x : system C A) (y : system C D) :
    (r.withRight D).crop s ((system C).mul x y) = (system C).mul (r.crop s x) y := by
  symm
  apply skin_injective
  rw [skin_mul]
  cases s
  · rw [skin_pos,skin_pos,skin_mul]
    exact CForm.project_tensor ..
  · rw [skin_neg,skin_neg,skin_mul]
    exact CForm.restrict_tensor ..

end Pin

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
