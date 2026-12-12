module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.TensorCone
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Cross

/-!
# External products of cell cochains: shifts and cones

Compatibility with the standard shifted and relative pairings.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx.Cross
open Cell

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C × D ⥤ E} {P : Cᵒᵖ ⥤ Cx} {Q : Dᵒᵖ ⥤ Cx} {R : Eᵒᵖ ⥤ Cx}
    (p : Cross F P Q R)
    {A A' : Cell C} {B B' : Cell D}

/-! ### Shifts -/

lemma cell_shiftLeft (A : Cell C) (B : Cell D) (s : ℤ) :
    (p.cell (A.shift s) B).Maps ((p.cell A B).shiftLeft (-s))
      (A.cohShiftIso P s).hom (Cx.Hom.id _)
      (((tensor F A B).cohShiftIso R s).hom.comp
        (pull R (tensorShiftLeft F A B s).inv)) := by
  intro i j k h x y
  ext ⟨a,b⟩ m
  obtain ⟨q,hq⟩ : ∃ q, B.deg b + q = j := ⟨j - B.deg b, by omega⟩
  simp [(tensorShiftLeft_inv_spot F A B s (a,b)).toRow.val_pull,
    val_cell_right _ _ _ _ _ _ hq (sub_add_cancel m q)]

private lemma sign_comm (a b s l : ℤ) :
    sign (a*s) * (sign (l*b)*sign (l*s)) = sign (s*a)*sign (s*l)*sign (l*b) := by
  rw [mul_comm a, mul_comm l s, mul_assoc, mul_comm (sign (l*b))]

lemma cell_shiftRight (A : Cell C) (B : Cell D) (s : ℤ) :
    (p.cell A (B.shift s)).Maps ((p.cell A B).shiftRight (-s))
      (Cx.Hom.id _) (B.cohShiftIso Q s).hom
      (((tensor F A B).cohShiftIso R s).hom.comp
        (pull R (tensorShiftRight F A B s).inv)) := by
  intro i j k h x y
  ext ⟨a,b⟩ m
  obtain ⟨l,hl⟩ : ∃ l, A.deg a + l = i := ⟨i - A.deg a, by omega⟩
  subst i
  simp [(tensorShiftRight_inv_spot F A B s (a,b)).toRow.val_pull,
    val_cell' _ _ _ _ _ _ (show A.deg a + l = _ from rfl)
      (show l + (m-l) = m by omega),
    mul_add, sign_add, ← mul_smul]
  rw [sign_comm]

variable {i j k i' j' k' s t : ℤ}

lemma H_cell_shiftLeft (h : i+j=k) (a : s+i'=i) (c : s+k'=k)
    (x : ((A.shift s).coh P).H i) (y : (B.coh Q).H j) :
    (tensor F A B).HShift R c
        ((pull R (tensorShiftLeft F A B s).inv).H k
          ((p.cell (A.shift s) B).H h x y)) =
      (p.cell A B).H (by omega) (A.HShift P a x) y := by
  rw [HShift_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    (p.cell_shiftLeft A B s).H, Cx.Hom.id_H, HShift_apply]
  exact Pairing.HEquiv_shiftLeft _ (show k + -s = k' by omega) h (by omega) _ _

lemma H_cell_shiftRight (h : i+j=k) (a : s+j'=j) (c : s+k'=k)
    (x : (A.coh P).H i) (y : ((B.shift s).coh Q).H j) :
    (tensor F A B).HShift R c
        ((pull R (tensorShiftRight F A B s).inv).H k
          ((p.cell A (B.shift s)).H h x y)) =
      sign (s*i) • (p.cell A B).H (by omega) x (B.HShift Q a y) := by
  rw [HShift_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    (p.cell_shiftRight A B s).H, Cx.Hom.id_H, HShift_apply,
    Pairing.HEquiv_shiftRight _ _ h (show j + -s = j' by omega)]
  simp

lemma e_cell_shift (h : i+j=k) (a : s+i'=i) (b : t+j'=j) (c : (s+t)+k'=k)
    (x : ((A.shift s).coh P).E i) (y : ((B.shift t).coh Q).E j) :
    (tensor F A B).eShift R c
        ((pull R (tensorShift F A B s t).inv).f k
          ((p.cell (A.shift s) (B.shift t)).f h x y)) =
      sign (t*i') • (p.cell A B).f (by omega) (A.eShift P a x) (B.eShift Q b y) := by
  ext ⟨u,v⟩ m
  obtain ⟨l,hl⟩ : ∃ l, A.deg u + l = i' := ⟨i' - A.deg u, by omega⟩
  have hl' : (A.shift s).deg u + l = i := by rw [shift_deg]; omega
  have hm : l + (m-l) = m := by omega
  rw [eShift_val, (tensorShift_inv_spot F A B s t (u,v)).toRow.val_pull,
    val_zsmul, p.val_cell' _ _ _ _ _ hl' hm, p.val_cell' _ _ _ _ _ hl hm]
  subst i'
  simp [mul_add, sign_add, ← mul_smul]
  rw [sign_comm]

lemma H_cell_shift (h : i+j=k) (a : s+i'=i) (b : t+j'=j) (c : (s+t)+k'=k)
    (x : ((A.shift s).coh P).H i) (y : ((B.shift t).coh Q).H j) :
    (tensor F A B).HShift R c
        ((pull R (tensorShift F A B s t).inv).H k
          ((p.cell (A.shift s) (B.shift t)).H h x y)) =
      sign (t*i') • (p.cell A B).H (by omega) (A.HShift P a x) (B.HShift Q b y) := by
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  obtain ⟨y,hy,rfl⟩ := cl_surj y
  rw [Pairing.H_cl _ _ hx hy, HShift_cl P a hx, HShift_cl Q b hy]
  have hz := (p.cell (A.shift s) (B.shift t)).cycle h hx hy
  rw [Cx.Hom.H_cl _ hz, HShift_cl _ _ (hz.map _), p.e_cell_shift h a b c,
    Pairing.H_cl _ _ ((eShift_cycle ..).mpr hx) ((eShift_cycle ..).mpr hy)]
  exact cl_zsmul _ (Pairing.cycle _ _ ((eShift_cycle ..).mpr hx) ((eShift_cycle ..).mpr hy))

/-! ### Cones -/

lemma cell_naturalityLeft (f : A ⟶ A') (B : Cell D) :
    (p.cell A' B).Maps (p.cell A B) (pull P f) (Cx.Hom.id _)
      (pull R (tensorMap F f (𝟙 B))) := by
  simpa using! p.cell_naturality f (𝟙 B)

lemma cell_naturalityRight (A : Cell C) (g : B ⟶ B') :
    (p.cell A B').Maps (p.cell A B) (Cx.Hom.id _) (pull Q g)
      (pull R (tensorMap F (𝟙 A) g)) := by
  simpa using! p.cell_naturality (𝟙 A) g

lemma cell_coneLeft (f : A ⟶ A') (B : Cell D) :
    (p.cell (Cell.cone f) B).Maps
      (fiber.pairingLeft _ _ (p.cell_naturalityLeft f B))
      (cohConeIso P f).hom (Cx.Hom.id _)
      ((cohConeIso R _).hom.comp (pull R (tensorConeLeft F f B).inv)) := by
  intro i j k h x y
  ext ⟨a,b⟩ m
  · simp [(tensorConeLeft_inv_spot_inr F f B a b).toRow.val_pull, val_cell]
    rfl
  · obtain ⟨q,hq⟩ : ∃ q, B.deg b + q = j := ⟨j - B.deg b, by omega⟩
    simp [(tensorConeLeft_inv_spot_inl F f B a b).toRow.val_pull,
      val_cell_right _ _ _ _ _ _ hq (sub_add_cancel m q)]

lemma cell_coneRight (A : Cell C) (g : B ⟶ B') :
    (p.cell A (Cell.cone g)).Maps
      (fiber.pairingRight _ _ (p.cell_naturalityRight A g))
      (Cx.Hom.id _) (cohConeIso Q g).hom
      ((cohConeIso R _).hom.comp (pull R (tensorConeRight F A g).inv)) := by
  intro i j k h x y
  ext ⟨a,b⟩ m
  · simp [(tensorConeRight_inv_spot_inr F A g a b).toRow.val_pull, val_cell]
    rfl
  · obtain ⟨l,hl⟩ : ∃ l, A.deg a + l = i := ⟨i - A.deg a, by omega⟩
    simp [(tensorConeRight_inv_spot_inl F A g a b).toRow.val_pull,
      val_cell' _ _ _ _ _ _ hl (show l + (m-l) = m by omega)]
    subst i
    rw [mul_add, mul_one, sign_add, sign_add, mul_smul, mul_smul, smul_comm (sign (l * _))]

lemma H_cell_coneLeft_δ (f : A ⟶ A') (hi : i+1=i') (hk : k+1=k') (h : i+j=k)
    (x : (A.coh P).H i) (y : (B.coh Q).H j) :
    (pull R (tensorConeLeft F f B).inv).H k'
        ((p.cell (Cell.cone f) B).H (by omega) (coneδ P f hi x) y) =
      coneδ R _ hk ((p.cell A B).H h x y) := by
  apply (iso_qiso (cohConeIso R _) _).1
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    (p.cell_coneLeft ..).H, cohConeIso_coneδ, cohConeIso_coneδ, Cx.Hom.id_H]
  exact fiber.pairingLeft_δ ..

lemma H_cell_coneRight_δ (g : B ⟶ B') (hj : j+1=j') (hk : k+1=k') (h : i+j=k)
    (x : (A.coh P).H i) (y : (B.coh Q).H j) :
    (pull R (tensorConeRight F A g).inv).H k'
        ((p.cell A (Cell.cone g)).H (by omega) x (coneδ Q g hj y)) =
      sign i • coneδ R _ hk ((p.cell A B).H h x y) := by
  apply (iso_qiso (cohConeIso R _) _).1
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, map_zsmul,
    (p.cell_coneRight ..).H, cohConeIso_coneδ, cohConeIso_coneδ, Cx.Hom.id_H]
  exact fiber.pairingRight_δ ..

end OAI.NumberTheory.Transcendence.Cx.Cross
