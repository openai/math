module

public import OAI.NumberTheory.Transcendence.Geo.Topos.DiagramRG
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohNat

/-!
# Cohomology of cells of diagram coefficients

Convenience API for functorial operations.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence

universe u

def Cx.isoH {X Y : Cx.{u}} (e : X ≅ Y) (i : ℤ) : X.H i ≃+ Y.H i where
  __ := e.hom.H i
  invFun := e.inv.H i
  left_inv x := by
    change ((e.inv.H i).comp _) x = x
    rw [← Hom.comp_H]
    change (e.hom ≫ e.inv).H _ _ = _
    rw [e.hom_inv_id]
    exact congrArg (fun f : X.H i →+ X.H i => f x) (Hom.id_H i)
  right_inv x := by
    change ((e.hom.H i).comp _) x = x
    rw [← Hom.comp_H]
    change (e.inv ≫ e.hom).H _ _ = _
    rw [e.inv_hom_id]
    exact congrArg (fun f : Y.H i →+ Y.H i => f x) (Hom.id_H i)

lemma Cx.isoH_apply {X Y : Cx.{u}} (e : X ≅ Y) (i : ℤ) (x) : isoH e i x = e.hom.H i x := rfl

lemma Cx.isoH_symm {X Y : Cx.{u}} (e : X ≅ Y) (i : ℤ) :
    (isoH e i).symm = isoH e.symm i := rfl

lemma Cx.Hom.H_square {X : Cx} {Y : Cx} {Y' : Cx} {Z : Cx}
    {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z} {f' : X ⟶ₖ Y'} {g' : Y' ⟶ₖ Z}
    (h : g.comp f = g'.comp f') (i : ℤ) (x) :
    g.H i (f.H i x) = g'.H i (f'.H i x) := by
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← comp_H, ← comp_H, h]

namespace Coeffs

variable {I : Type*} [Category* I] {J : Type*} [Category* J]
variable {S : Sites J} {T : Sites J} {U : Sites J}
variable {K : Type*} [Ring K] {L : Type*} [Ring L] {σ : K →+* L}

abbrev hcell (M : Coeffs S) (A : Cell J) (i : ℤ) := (A.coh M.Rsections).H i

section

variable (M : Coeffs S) {A B C : Cell J}

def hpull (f : A ⟶ B) (i : ℤ) : M.hcell B i →+ M.hcell A i :=
  (Cell.pull M.Rsections f).H i

@[simp] lemma hpull_id (i : ℤ) : M.hpull (𝟙 A) i = AddMonoidHom.id _ := by
  rw [hpull, Cell.pull_id]
  exact Cx.Hom.id_H i

lemma hpull_comp (f : A ⟶ B) (g : B ⟶ C) (i : ℤ) :
    M.hpull (f ≫ g) i = (M.hpull f i).comp (M.hpull g i) := by
  rw [hpull, Cell.pull_comp]
  exact Cx.Hom.comp_H ..

lemma hpull_smul [M.Scalar K] (f : A ⟶ B) (i : ℤ) (r : K) (x) :
    M.hpull f i (r • x) = r • M.hpull f i x :=
  (Cell.pull_linear _ K f).H_smul r x

def hpre (F : I ⥤ J) (A : Cell I) (i : ℤ) :
    M.hcell (A.map F) i ≃+ (M.pre F).hcell A i :=
  Cx.isoH (A.cohMapIso F M.Rsections) i

lemma hpre_apply (F : I ⥤ J) (A : Cell I) (i : ℤ) (x) :
    M.hpre F A i x = (A.cohMapIso F M.Rsections).hom.H i x := rfl

attribute [local instance] Cx.ScalarF.comp'
lemma hpre_smul [M.Scalar K] (F : I ⥤ J) (A : Cell I) (i : ℤ) (r : K) (x) :
    M.hpre F A i (r • x) = r • M.hpre F A i x :=
  (A.cohMapIso_linear F M.Rsections K).H_smul r x

lemma hpre_naturality (F : I ⥤ J) {A B : Cell I} (f : A ⟶ B) (i : ℤ) (x) :
    M.hpre F A i (M.hpull (Cell.mapMap F f) i x) =
      (M.pre F).hpull f i (M.hpre F B i x) := by
  rw [hpre_apply, hpre_apply]
  unfold hpull
  exact Cx.Hom.H_square (Cell.cohMapIso_naturality ..) i x

end

namespace Arrow

variable {M : Coeffs S} {N : Coeffs T} {P : Coeffs U}

def hcell (u : M.Arrow N) (A : Cell J) (i : ℤ) : M.hcell A i →+ N.hcell A i :=
  (A.cohNat u.rg).H i

@[simp] lemma hcell_id (A : Cell J) (i : ℤ) :
    (id M).hcell A i = AddMonoidHom.id _ := by
  rw [hcell, rg_id, Cell.cohNat_id, Cx.Hom.id_H]

lemma hcell_comp (v : N.Arrow P) (u : M.Arrow N) (A : Cell J) (i : ℤ) :
    (v.comp u).hcell A i = (v.hcell A i).comp (u.hcell A i) := by
  unfold hcell
  rw [rg_comp, Cell.cohNat_comp, Cx.Hom.comp_H]

lemma Semilinear.hcell_smul [M.Scalar K] [N.Scalar L] {u : M.Arrow N}
    (h : u.Semilinear σ) (A : Cell J) (i : ℤ) (r : K) (x) :
    u.hcell A i (r • x) = σ r • u.hcell A i x :=
  (Cell.cohNat_semilinear h.rg).H_smul ..

lemma Linear.hcell_smul [M.Scalar K] [N.Scalar K] {u : M.Arrow N}
    (h : u.Linear K) (A : Cell J) (i : ℤ) (r : K) (x) :
    u.hcell A i (r • x) = r • u.hcell A i x :=
  h.semi.hcell_smul ..

lemma hcell_naturality (u : M.Arrow N) {A B : Cell J} (f : A ⟶ B) (i : ℤ) (x) :
    N.hpull f i (u.hcell B i x) = u.hcell A i (M.hpull f i x) :=
  Cx.Hom.H_square (Cell.cohNat_naturality ..) i x

lemma hcell_pre (u : M.Arrow N) (F : I ⥤ J) (A : Cell I) (i : ℤ) (x) :
    N.hpre F A i (u.hcell _ i x) =
      (u.pre F).hcell A i (M.hpre F A i x) :=
  Cx.Hom.H_square (Cell.cohMapIso_nat ..) i x

lemma hcell_square {T' : Sites J} {N' : Coeffs T'}
    {u : M.Arrow N} {v : N.Arrow P} {u' : M.Arrow N'} {v' : N'.Arrow P}
    (h : v.comp u = v'.comp u') (A : Cell J) (i : ℤ) (x) :
    v.hcell A i (u.hcell A i x) = v'.hcell A i (u'.hcell A i x) := by
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← hcell_comp, ← hcell_comp, h]

end Arrow

namespace Hom

variable {M : Coeffs S} {N : Coeffs S} {P : Coeffs S}

def hcell (u : M.Hom N) (A : Cell J) (i : ℤ) : M.hcell A i →+ N.hcell A i :=
  (A.cohNat u.rg).H i

@[simp] lemma hcell_id (A : Cell J) (i : ℤ) :
    (id M).hcell A i = AddMonoidHom.id _ := by
  rw [hcell, rg_id, Cell.cohNat_id, Cx.Hom.id_H]

lemma hcell_comp (v : N.Hom P) (u : M.Hom N) (A : Cell J) (i : ℤ) :
    (v.comp u).hcell A i = (v.hcell A i).comp (u.hcell A i) := by
  unfold hcell
  rw [rg_comp, Cell.cohNat_comp, Cx.Hom.comp_H]

lemma Semilinear.hcell_smul [M.Scalar K] [N.Scalar L] {u : M.Hom N}
    (h : u.Semilinear σ) (A : Cell J) (i : ℤ) (r : K) (x) :
    u.hcell A i (r • x) = σ r • u.hcell A i x :=
  (Cell.cohNat_semilinear h.rg).H_smul ..

lemma Linear.hcell_smul [M.Scalar K] [N.Scalar K] {u : M.Hom N}
    (h : u.Linear K) (A : Cell J) (i : ℤ) (r : K) (x) :
    u.hcell A i (r • x) = r • u.hcell A i x :=
  h.semi.hcell_smul ..

lemma hcell_naturality (u : M.Hom N) {A B : Cell J} (f : A ⟶ B) (i : ℤ) (x) :
    N.hpull f i (u.hcell B i x) = u.hcell A i (M.hpull f i x) :=
  Cx.Hom.H_square (Cell.cohNat_naturality ..) i x

lemma hcell_pre (u : M.Hom N) (F : I ⥤ J) (A : Cell I) (i : ℤ) (x) :
    N.hpre F A i (u.hcell _ i x) =
      (u.pre F).hcell A i (M.hpre F A i x) :=
  Cx.Hom.H_square (Cell.cohMapIso_nat ..) i x

lemma hcell_square {N' : Coeffs S}
    {u : M.Hom N} {v : N.Hom P} {u' : M.Hom N'} {v' : N'.Hom P}
    (h : v.comp u = v'.comp u') (A : Cell J) (i : ℤ) (x) :
    v.hcell A i (u.hcell A i x) = v'.hcell A i (u'.hcell A i x) := by
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← hcell_comp, ← hcell_comp, h]

end Hom

lemma Hom.hcell_arrow {M : Coeffs S} {N : Coeffs S} (u : M.Hom N) (A : Cell J) (i : ℤ) :
    u.arrow.hcell A i = u.hcell A i := by rw [Arrow.hcell, Hom.hcell, Hom.rg_arrow]

end Coeffs

namespace Sites

variable {I : Type*} [Category* I] {J : Type*} [Category* J]
variable {S : Sites J} {T : Sites J} {U : Sites J}

/-- With constant integer coefficients. -/
abbrev hcellZ (S : Sites J) (A : Cell J) (i : ℤ) :=
  (Coeffs.const S (Cx.single 0 ℤ)).hcell A i

def Map.hcellZ (u : T.Map S) (A : Cell J) (i : ℤ) :
    S.hcellZ A i →+ T.hcellZ A i :=
  (Coeffs.Arrow.const u (.id _)).hcell A i

@[simp] lemma Map.hcellZ_id (A : Cell J) (i : ℤ) :
    (id S).hcellZ A i = AddMonoidHom.id _ := by
  rw [hcellZ, Coeffs.Arrow.const_id, Coeffs.Arrow.hcell_id]

lemma Map.hcellZ_comp (u : T.Map S) (v : U.Map T) (A : Cell J) (i : ℤ) :
    (u.comp v).hcellZ A i = (v.hcellZ A i).comp (u.hcellZ A i) := by
  unfold hcellZ
  rw [← Coeffs.Arrow.hcell_comp, ← Coeffs.Arrow.const_comp]
  rfl

end Sites

end OAI.NumberTheory.Transcendence
