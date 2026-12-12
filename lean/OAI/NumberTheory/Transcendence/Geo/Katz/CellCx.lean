module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Hcell
public import OAI.NumberTheory.Transcendence.Geo.Topos.Cart
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Coefficient operations on Cell hypercohomology

Wrap the Cell complex computing `hcell`. Record additivity, scalars, and
preservation of quasi-isomorphisms, homotopy cartesian squares and short
exact sequences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Coeffs

open CategoryTheory

variable {J : Type*} [Category* J]
variable {S : Sites J} {T : Sites J} {U : Sites J}
variable {K : Type*} [Ring K] {L : Type*} [Ring L] {σ : K →+* L}

abbrev cellCx (M : Coeffs S) (A : Cell J) : Cx :=
  A.coh M.Rsections

namespace Arrow
variable {M : Coeffs S} {N : Coeffs T} {P : Coeffs U}

def cellCx (u : M.Arrow N) (A : Cell J) : M.cellCx A ⟶ₖ N.cellCx A :=
  A.cohNat u.rg

lemma hcell_eq (u : M.Arrow N) (A : Cell J) (i : ℤ) :
    u.hcell A i = (u.cellCx A).H i := rfl

lemma cellCx_id (A : Cell J) :
    (id M).cellCx A = .id _ := by
  unfold cellCx
  rw [rg_id, Cell.cohNat_id]

lemma cellCx_comp (v : N.Arrow P) (u : M.Arrow N) (A : Cell J) :
    (v.comp u).cellCx A = (v.cellCx A).comp (u.cellCx A) := by
  unfold cellCx
  rw [rg_comp, Cell.cohNat_comp]

lemma Semilinear.cellCx [M.Scalar K] [N.Scalar L] {u : M.Arrow N}
    (h : u.Semilinear σ) (A : Cell J) : (u.cellCx A).Semilinear σ :=
  Cell.cohNat_semilinear h.rg

lemma Linear.cellCx [M.Scalar K] [N.Scalar K] {u : M.Arrow N}
    (h : u.Linear K) (A : Cell J) : (u.cellCx A).Linear K :=
  Cell.cohNat_linear h.rg

end Arrow

namespace Hom
variable {M : Coeffs S} {N : Coeffs S} {P : Coeffs S}

def cellCx (u : M.Hom N) (A : Cell J) : M.cellCx A ⟶ₖ N.cellCx A :=
  A.cohNat u.rg

lemma hcell_eq (u : M.Hom N) (A : Cell J) (i : ℤ) :
    u.hcell A i = (u.cellCx A).H i := rfl

lemma cellCx_id (A : Cell J) :
    (id M).cellCx A = .id _ := by
  unfold cellCx
  rw [rg_id, Cell.cohNat_id]

lemma cellCx_comp (v : N.Hom P) (u : M.Hom N) (A : Cell J) :
    (v.comp u).cellCx A = (v.cellCx A).comp (u.cellCx A) := by
  unfold cellCx
  rw [rg_comp, Cell.cohNat_comp]

lemma Semilinear.cellCx [M.Scalar K] [N.Scalar L] {u : M.Hom N}
    (h : u.Semilinear σ) (A : Cell J) : (u.cellCx A).Semilinear σ :=
  Cell.cohNat_semilinear h.rg

lemma Linear.cellCx [M.Scalar K] [N.Scalar K] {u : M.Hom N}
    (h : u.Linear K) (A : Cell J) : (u.cellCx A).Linear K :=
  Cell.cohNat_linear h.rg

lemma cellCx_arrow (u : M.Hom N) (A : Cell J) :
    u.arrow.cellCx A = u.cellCx A := by
  unfold Arrow.cellCx cellCx
  rw [rg_arrow]

lemma cellCx_zero (A : Cell J) :
    (0 : M.Hom N).cellCx A = 0 := by
  unfold cellCx
  rw [rg_zero, Cell.cohNat_zero]

lemma cellCx_add (u v : M.Hom N) (A : Cell J) :
    (u + v).cellCx A = u.cellCx A + v.cellCx A := by
  unfold cellCx
  rw [rg_add, Cell.cohNat_add]

lemma cellCx_sub (u v : M.Hom N) (A : Cell J) :
    (u - v).cellCx A = u.cellCx A - v.cellCx A := by
  rw [eq_sub_iff_add_eq, ← cellCx_add, sub_add_cancel]

lemma cellCx_neg (u : M.Hom N) (A : Cell J) :
    (-u).cellCx A = -u.cellCx A := by
  rw [← zero_sub, cellCx_sub, cellCx_zero, zero_sub]

lemma hcell_zero (A : Cell J) (i : ℤ) :
    (0 : M.Hom N).hcell A i = 0 := by
  rw [hcell_eq, cellCx_zero, Cx.Hom.zero_H]

lemma hcell_add (u v : M.Hom N) (A : Cell J) (i : ℤ) :
    (u + v).hcell A i = u.hcell A i + v.hcell A i := by
  rw [hcell_eq, cellCx_add, Cx.Hom.add_H]
  rfl

lemma hcell_sub (u v : M.Hom N) (A : Cell J) (i : ℤ) :
    (u - v).hcell A i = u.hcell A i - v.hcell A i := by
  rw [eq_sub_iff_add_eq, ← hcell_add, sub_add_cancel]

lemma hcell_neg (u : M.Hom N) (A : Cell J) (i : ℤ) :
    (-u).hcell A i = -u.hcell A i := by
  rw [← zero_sub, hcell_sub, hcell_zero, zero_sub]

lemma Qiso.cellCx {u : M.Hom N} (h : u.Qiso) (A : Cell J) :
    (u.cellCx A).Qiso :=
  A.qiso_cohNat fun _ => (h _).rg

lemma Qiso.bijective_hcell {u : M.Hom N} (h : u.Qiso) (A : Cell J) (i : ℤ) :
    Function.Bijective (u.hcell A i) :=
  h.cellCx A i

end Hom

variable {M : Coeffs S}

lemma cellCx_smulMap [M.Scalar K] (r : K) (A : Cell J) :
    (M.smulMap r).cellCx A = (M.cellCx A).smulMap r := by
  unfold Hom.cellCx
  ext
  rw [Cell.val_cohNat, rg_smulMap_app]
  rfl

lemma hcell_smulMap [M.Scalar K] (r : K) (A : Cell J) (i : ℤ) (x) :
    (M.smulMap r).hcell A i x = r • x := by
  rw [Hom.hcell_eq, cellCx_smulMap]
  rfl

variable {N : Coeffs S} {P : Coeffs S} {Q : Coeffs S}

lemma isCart_cellCx {t : M.Hom N} {l : M.Hom P} {r : N.Hom Q} {b : P.Hom Q}
    (h : ∀ j, CxSh.IsCart (t.app j) (l.app j) (r.app j) (b.app j))
    (A : Cell J) :
    Cx.IsCart (t.cellCx A) (l.cellCx A) (r.cellCx A) (b.cellCx A) :=
  A.isCart_cohNat fun _ => (h _).rg

lemma shortExact_cellCx {u : M.Hom N} {v : N.Hom P}
    (h : ∀ j, CxSh.ShortExact (u.app j) (v.app j))
    (A : Cell J) :
    Cx.ShortExact (u.cellCx A) (v.cellCx A) :=
  A.shortExact_cohNat fun _ => (h _).rg

end OAI.NumberTheory.Transcendence.Coeffs
