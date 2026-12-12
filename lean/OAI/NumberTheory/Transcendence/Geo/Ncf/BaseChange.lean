module

public import OAI.NumberTheory.Transcendence.Geo.Ncf.Defs
public import OAI.NumberTheory.Transcendence.Geo.Point.CartNat
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-! # Base changes of normal crossings families -/

public section

open CategoryTheory

namespace AlgebraicGeometry

open Scheme.IdealSheafData

variable {T S X T' S' X' : Scheme.{0}} {ι : Type}
variable {s : S ⟶ T} {s' : S' ⟶ T'} {f : X ⟶ S} {f' : X' ⟶ S'}
variable {D : S.IdealSheafData} {m : ι → ℕ} {V : ι → X.IdealSheafData}
variable {i : T' ⟶ T} {j : S' ⟶ S} {k : X' ⟶ X}

lemma NcfBase.baseChange (h : NcfBase s D) (sq : IsPullback j s' s i) :
    NcfBase s' (D.comap j) where
  snc := h.snc.baseChange sq
  rdim x := by
    have := h.snc.smooth
    rw [Scheme.Hom.rdim_baseChange sq x, h.rdim]

lemma NcfBase.precomp (h : NcfBase s D) (j : S' ⟶ S) [Etale j] :
    NcfBase (j ≫ s) (D.comap j) where
  snc := h.snc.precomp j
  rdim x := by
    have := h.snc.smooth
    rw [Scheme.Hom.rdim_comp, h.rdim, Scheme.Hom.rdim_of_etale, zero_add]

lemma NcfShape.baseChange (h : NcfShape s D m) (sq : IsPullback j s' s i) :
    NcfShape s' (D.comap j) m where
  base := h.base.baseChange sq
  pos := h.pos
  unit l z := by simpa using (h.unit l (i z)).map (i.mapOs z)

lemma NcfShape.precomp (h : NcfShape s D m) (j : S' ⟶ S) [Etale j] :
    NcfShape (j ≫ s) (D.comap j) m where
  base := h.base.precomp j
  pos := h.pos
  unit := h.unit

variable [Fintype ι]

namespace Ncf

lemma of_isPullback (h : Ncf s D m f V) (pb : IsPullback k f' f j)
    (h' : NcfShape s' (D.comap j) m)
    (snc : (f' ≫ s').SNC (fun l ↦ (V l).comap k)) :
    Ncf s' (D.comap j) m f' (fun l ↦ (V l).comap k) where
  shape := h'
  snc := snc
  divisor := by rw [← comap_comp, ← pb.w, comap_comp, h.divisor]; simp
  smooth x hx := by
    refine Scheme.Hom.SmoothAt.baseChange pb (h.smooth _ ?_)
    rw [support_comap] at hx
    rw [← Scheme.Hom.comp_apply, pb.w]
    exact hx

lemma baseChange (h : Ncf s D m f V) (sq : IsPullback j s' s i)
    (pb : IsPullback k f' f j) :
    Ncf s' (D.comap j) m f' (fun l ↦ (V l).comap k) :=
  h.of_isPullback pb (h.shape.baseChange sq) (h.snc.baseChange (pb.paste_vert sq))

lemma restrict (h : Ncf s D m f V) [Etale j] (pb : IsPullback k f' f j) :
    Ncf (j ≫ s) (D.comap j) m f' (fun l ↦ (V l).comap k) := by
  apply h.of_isPullback pb (h.shape.precomp j)
  have : Etale k := MorphismProperty.of_isPullback pb.flip inferInstance
  rw [← Category.assoc, ← pb.w, Category.assoc]
  exact h.snc.precomp k

end Ncf

namespace NcfDiagram

universe v u

variable {J : Type u} [Category.{v} J] {F : J ⥤ SFT S} {F' : J ⥤ SFT S'}

/-- Pull back vertical labels. -/
noncomputable abbrev comapV (a : SFT.CartNat j F' F)
    (V : ∀ b, ι → (F.obj b).X.IdealSheafData)
    (b : J) (l : ι) : (F'.obj b).X.IdealSheafData :=
  (V b l).comap (a.app b).hom

variable {V : ∀ b, ι → (F.obj b).X.IdealSheafData}

lemma of_cart (h : NcfDiagram s D m F V) (a : SFT.CartNat j F' F)
    (h' : NcfShape s' (D.comap j) m)
    (hn : ∀ b, Ncf s' (D.comap j) m (F'.obj b).π (comapV a V b)) :
    NcfDiagram s' (D.comap j) m F' (comapV a V) where
  shape := h'
  ncf := hn
  projective b := IsProjective.of_isPullback (a.app b).pb (h.projective b)
  comap g l := by
    unfold comapV
    rw [← comap_comp, a.naturality, comap_comp, h.comap]

lemma baseChange (h : NcfDiagram s D m F V) (sq : IsPullback j s' s i)
    (a : SFT.CartNat j F' F) :
    NcfDiagram s' (D.comap j) m F' (comapV a V) :=
  h.of_cart a (h.shape.baseChange sq) (fun b ↦ (h.ncf b).baseChange sq (a.app b).pb)

lemma restrict (h : NcfDiagram s D m F V) [Etale j]
    (a : SFT.CartNat j F' F) :
    NcfDiagram (j ≫ s) (D.comap j) m F' (comapV a V) :=
  h.of_cart a (h.shape.precomp j) (fun b ↦ (h.ncf b).restrict (a.app b).pb)

end NcfDiagram
end AlgebraicGeometry
