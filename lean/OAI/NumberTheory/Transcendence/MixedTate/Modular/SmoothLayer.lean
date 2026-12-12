module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SingularLayer
public import OAI.NumberTheory.Transcendence.Geo.An.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmp
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
public import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
import OAI.NumberTheory.Transcendence.Geo.SA.Topology

/-!
# Smooth differential form classes

The singular layer `Hs` on schemes, related to integration classes.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.Zeta

open Cell Betti Elliptic Kernel Analytic Form

theorem Generated.assemblyStep [Cell.KunB] : Generated := by
  intro A B k P zero add gen z
  exact Cell.crossB_induction Qc ℂ z zero @gen add

variable {X Y : SchFT ℚ} {i j k : ℤ}

theorem cup_assoc {ij jk l : ℤ} (h : i+j=ij) (g : j+k=jk) (e : ij+k=l)
    (x : Hs X i) (y : Hs X j) (z : Hs X k) :
    cup e (cup h x y) z = cup (by omega) x (cup g y z) := by
  apply plain.injective
  simp only [plain_cup]
  exact cupH_assoc h g e ..

def konst (X : SchFT ℚ) (a : ℂ) : Hs X 0 :=
  plain.symm (constClass _ a)

theorem plain_konst (X : SchFT ℚ) (a : ℂ) :
    plain (konst X a) = constClass _ a :=
  plain.apply_symm_apply _

theorem konst_surj [PathConnectedSpace (X.pt Qc)] :
    Function.Surjective (konst X) :=
  plain.symm.surjective.comp constClass_bijective.surjective

theorem sp_konst (f : X ⟶ Y) (a : ℂ) :
    sp f (konst Y a) = konst X a := by
  apply plain.injective
  simp [plain_sp, plain_konst]

theorem konst_cup (a : ℂ) (x : Hs X i) :
    cup (zero_add i) (konst X a) x = a • x := by
  apply plain.injective
  simp [plain_cup, plain_konst]

theorem cup_konst (x : Hs X i) (a : ℂ) :
    cup (add_zero i) x (konst X a) = a • x := by
  apply plain.injective
  simp [plain_cup, plain_konst]

/-! ## Rational classes and coefficient conjugation -/

variable {A B : CellQ}

def RatH (x : H A i) : Prop :=
  x ∈ Set.range (A.castB Qc i ℚ ℂ)

def barH : H A i →+ H A i :=
  A.postS _ i (starRingEnd ℂ).toAddMonoidHom

theorem RatH.plain {x : Hs X i} (h : RatH x) :
    ∃ y, (post _ (algebraMap ℚ ℂ).toAddMonoidHom).H i y = plain x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨_, (singleS_postS (SFT.anFunctor Qc) ℚ (algebraMap ℚ ℂ).toAddMonoidHom a).symm⟩

theorem barH_plain (x : Hs X i) :
    plain (barH x) = (post _ (starRingEnd ℂ).toAddMonoidHom).H i (plain x) :=
  singleS_postS (SFT.anFunctor Qc) ℂ (starRingEnd ℂ).toAddMonoidHom x

theorem RatH.barH {x : H A i} (h : RatH x) : barH x = x := by
  obtain ⟨a, rfl⟩ := h
  rw [Zeta.barH, castB_apply, ← postS_comp_apply]
  congr 2
  ext y
  simp

theorem RatH.pull {x : H B i} (h : RatH x) (f : A ⟶ B) :
    RatH (hPull f x) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨pullB Qc ℚ i f a, postS_pullS ..⟩

theorem d_formPull (f : X ⟶ℤ Y) (x) :
    d (formPull f x) = formPull f (d x) := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*, formPull_of, QPull_d]

/-! ## Smooth classes -/

open TopologicalSpace in
theorem met (X : SchFT ℚ) : MetrizableSpace (X.pt Qc) :=
  Geo.SASpace.metrizable Set.univ _

attribute [local instance] met

/-- Singular class of a differential form (if closed). -/
def formH [Smooth X.π] [DrCmp] (i : ℤ) (a : QForm X) : Hs X i :=
  plain.symm (drIso _ i (Form.cls i a))

variable [DrCmp] [Smooth X.π] [Smooth Y.π] {a b : QForm X}

theorem plain_formH (i : ℤ) (a : QForm X) :
    plain (formH i a) = drIso _ i (cls i a) :=
  plain.apply_symm_apply _

theorem int_formH (i : ℤ) (ha : d a = 0) :
    (restrictSmooth ℂ _).H i (plain (formH i a)) = integralClass i a := by
  rw [plain_formH]
  exact restrictSmooth_drIso_cls i ha

theorem formH_surj (x : Hs X i) :
    ∃ a : QForm X, a.HasDeg i ∧ d a = 0 ∧ formH i a = x := by
  obtain ⟨y, hy⟩ := (plain.symm.surjective.comp (drIso (X.pt Qc) i).surjective) x
  obtain ⟨a, ag, da, rfl⟩ := cls_surj y
  exact ⟨a, ag, da, hy⟩

theorem formH_zero (i : ℤ) : formH i (0 : QForm X) = 0 := by simp [formH]

theorem formH_smul (i : ℤ) (c : ℂ) (ha : d a = 0) :
    formH i (c • a) = c • formH i a := by simp [formH, ha]

theorem formH_sum {I : Type*} (i : ℤ) (s : Finset I) (a : I → QForm X)
    (h : ∀ j ∈ s, d (a j) = 0) :
    formH i (∑ j ∈ s, a j) = ∑ j ∈ s, formH i (a j) := by
  simp only [formH, cls_sum i s a h, map_sum]

theorem sp_formH (f : X ⟶ Y) (i : ℤ) {a : QForm Y} (ha : d a = 0) :
    sp f (formH i a) = formH i (QPull f a) := by
  have hf (x) : SmoothAt (f.an Qc) x :=
    regAt_subtype.mpr ((f.hom.regAt_pt _).comp regAt_subtype_val)
  apply plain.injective
  erw [plain_sp, plain_formH, plain_formH, ← drIso_pull _ hf, pullGlobalCx,
    pullCx_cls _ _ _ _ ha]
  rfl

theorem cup_formH (e : i+j=k) (hb : b.HasDeg j) (ha : d a = 0) (h : d b = 0) :
    cup e (formH i a) (formH j b) = formH k (a * b) := by
  apply plain.injective
  rw [plain_cup, plain_formH, plain_formH, plain_formH, ← drIso_cup, cup_cls' e hb ha h]

theorem formH_one : formH 0 (1 : QForm X) = konst X 1 := by
  apply plain.injective
  rw [plain_formH, drIso_one, plain_konst]

theorem formH_add (i : ℤ) (ha : d a = 0) (hb : d b = 0) :
    formH i (a+b) = formH i a + formH i b := by simp [formH, ha, hb]

theorem formH_neg (i : ℤ) (ha : d a = 0) :
    formH i (-a) = -formH i a := by simp [formH, ha]

theorem prod_formH (e : i+j=k) {y : QForm Y} (hy : y.HasDeg j) (ha : d a = 0) (h : d y = 0) :
    prod e (formH i a) (formH j y) = formH k (prodForm a y) := by
  rw [prod_cup, sp_formH _ _ ha, sp_formH _ _ h, prodForm]
  exact cup_formH e (hy.pull ..) (by rw [← QPull_d, ha, map_zero])
    (by rw [← QPull_d, h, map_zero])

theorem zp_formH (f : Y ⟶ℤ X) (i : ℤ) (ha : d a = 0) :
    zp f (formH i a) = formH i (formPull f a) := by
  induction f using FreeAbelianGroup.induction_on with
  | of => rw [zp_of, formPull_of, sp_formH _ _ ha]
  | _ => simp [*, formH_zero, formH_add, formH_neg, d_formPull]

end OAI.NumberTheory.Transcendence.MixedTate.Zeta
