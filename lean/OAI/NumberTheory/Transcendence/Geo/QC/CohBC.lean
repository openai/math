module

public import OAI.NumberTheory.Transcendence.Geo.QC.Comparison
public import OAI.NumberTheory.Transcendence.Geo.QC.Affine
public import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact
import OAI.NumberTheory.Transcendence.Geo.QC.Push

/-!
# Coherent base change

* `QC.cohBC`: comparison for any dévissage predicate that admits HBC
  cases with flatness. For example this covers derived base change.
* `QC.cohRBC`: derived base change, with `rbc_terms`, `rbc_cohom`, `rbc_cut`.
* `QC.flatBC`: ordinary flat base change.
* See `QC.Comparison` file for the API, in particular deductions for
  complexes (`terms` and `cohom`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

universe u v

namespace Cx.MapDevissage
variable {R S : Type*} [CommRing R] [CommRing S]

def rbc (σ : R →+* S) : MapDevissage σ where
  good f := f.RBC σ
  zero := Hom.RBC.of_acyclic
  iff_qiso := Hom.rbc_iff_square
  short e e' hf hg _ i p j q a b h :=
    ⟨fun f => e.mid_rbc e' i p j q a b f hg h, fun g => e.left_rbc e' i p j q a b hf g h⟩

lemma forBC_rbc (σ : R →+* S) : (rbc σ).ForBC :=
  fun h => h.rbc

end Cx.MapDevissage

variable {A B : Type} [CommRing A] [CommRing B] {σ : A →+* B}

namespace Cx.MapDevissage

variable (P : MapDevissage.{u,v} σ)

section

variable {D L R I : Cx.{u}} {D' L' R' I' : Cx.{v}}
variable [D.Scalar A] [L.Scalar A] [R.Scalar A] [I.Scalar A]
  [D'.Scalar B] [L'.Scalar B] [R'.Scalar B] [I'.Scalar B]
variable {l : D ⟶ₖ L} {r : D ⟶ₖ R} {a : L ⟶ₖ I} {b : R ⟶ₖ I}
  {l' : D' ⟶ₖ L'} {r' : D' ⟶ₖ R'} {a' : L' ⟶ₖ I'} {b' : R' ⟶ₖ I'}

lemma mv {f : D ⟶ₖ D'} {g : L ⟶ₖ L'} {h : R ⟶ₖ R'} {i : I ⟶ₖ I'}
    (e : ShortExact (prod.lift l r) (MV.diff a b))
    (e' : ShortExact (prod.lift l' r') (MV.diff a' b'))
    (hf : f.Semilinear σ) (hg : g.Semilinear σ)
    (hh : h.Semilinear σ) (hi : i.Semilinear σ)
    (hl : l.Linear A) (hr : r.Linear A) (ha : a.Linear A) (hb : b.Linear A)
    (hl' : l'.Linear B) (hr' : r'.Linear B) (ha' : a'.Linear B) (hb' : b'.Linear B)
    (wl : g.comp l = l'.comp f) (wr : h.comp r = r'.comp f)
    (wa : i.comp a = a'.comp g) (wb : i.comp b = b'.comp h)
    (pg : P.good g) (ph : P.good h) (pi : P.good i) :
    P.good f := by
  refine (P.short e e' hf (prodSemi hg hh) hi
    (prod.linear_lift hl hr) (MV.linear_diff ha hb)
    (prod.linear_lift hl' hr') (MV.linear_diff ha' hb')
    ?_ ?_ pi).mpr (P.prodGood hg hh pg ph)
  · ext j x : 1
    exact prod.ext (Hom.congr_f wl.symm x) (Hom.congr_f wr.symm x)
  · ext j x
    rw [Hom.comp_f, Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      MV.diff_f, MV.diff_f, map_sub]
    exact congrArg₂ (· - ·) (Hom.congr_f wa.symm (prod.fst x)) (Hom.congr_f wb.symm (prod.snd x))

end

section Spaces

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {C : CxSh.{0,u} (TopSite X)} {D : CxSh.{0,v} (TopSite Y)}
  [C.Scalar A] [D.Scalar B] {f : C.Arrow D}

/-- Dévissage predicate on comparison over an open set. -/
def goodOpen (f : C.Arrow D) (U : Opens X) : Prop :=
  P.good (f.onOpen (U := U) le_rfl)

lemma goodOpen_top (hf : f.Semilinear σ) :
    P.goodOpen f ⊤ ↔ P.good f.rg :=
  (P.iff_qiso hf.rg (hf.onOpen _) (C.linear_topRes _) (D.linear_topRes _)
    C.topRes_qiso D.topRes_qiso (f.onOpen_topRes _).symm).symm

lemma goodOpen_sup (hf : f.Semilinear σ) (U V : Opens X)
    (hu : P.goodOpen f U) (hv : P.goodOpen f V) (hi : P.goodOpen f (U ⊓ V)) :
    P.goodOpen f (U ⊔ V) :=
  P.mv (C.shortExact_sup U V) (D.shortExact_opens
    (D := f.base.invOpen (U ⊔ V)) (P := f.base.invOpen U) (Q := f.base.invOpen V)
    (I := f.base.invOpen (U ⊓ V))
    (fun _ => Or.inl) (fun _ => Or.inr) (fun _ => And.left) (fun _ => And.right) le_rfl le_rfl)
    (hf.onOpen le_rfl) (hf.onOpen le_rfl) (hf.onOpen le_rfl) (hf.onOpen le_rfl)
    (C.linear_resOpen _) (C.linear_resOpen _) (C.linear_resOpen _) (C.linear_resOpen _)
    (D.linear_resOpen _) (D.linear_resOpen _) (D.linear_resOpen _) (D.linear_resOpen _)
    (f.onOpen_res ..) (f.onOpen_res ..) (f.onOpen_res ..) (f.onOpen_res ..) hu hv hi

end Spaces

section

variable {S T : Site.{0}} {U : Sh.{0,0} S} {V : Sh.{0,0} T}
variable {F : AbSh.{0,u} S} {G : AbSh.{0,v} T} [F.Scalar A] [G.Scalar B]

/-- Single coefficients over an acyclic patch. -/
lemma good_single (bc : P.ForBC) (f : F.Arrow G)
    (k : Sh.Piece f.base U V) (hf : f.Semilinear σ)
    (hF : F.AcyclicOn U) (hG : G.AcyclicOn V)
    (h : IsBC σ (f.onSection k))
    (hf' : σ.Flat ∨ Module.Flat A (F.SectionsOn U)) (m : ℤ) :
    P.good ((f.single m).onCochains k) := by
  let e : F.SectionsOn U ≃ₗ[A] F.HOn U 0 :=
    { F.hZeroOn U with map_smul' := F.hZeroOn_smul U }
  apply bc
  · apply AbSh.Arrow.hbc_singleOn hf
    intro i
    by_cases hi : i = 0
    · subst i
      exact h.of_equiv_square e
        { G.hZeroOn V with map_smul' := G.hZeroOn_smul V }
        (fun x => (f.HOn_hZeroOn k x).symm)
    have := hF.subsingleton hi
    have := hG.subsingleton hi
    exact IsBC.of_subsingleton ..
  · refine hf'.imp_right fun hs i => ?_
    have : Module.Flat A (F.HOn U (i-m)) := by
      by_cases hi : i-m = 0
      · rw [hi]
        have : Module.Flat A (F.SectionsOn U) := hs
        exact Module.Flat.of_linearEquiv e.symm
      have := hF.subsingleton hi
      infer_instance
    exact Module.Flat.of_linearEquiv
      { F.shiftEquivOn U (sub_add_cancel i m) with map_smul' := AbSh.shiftEquivOn_smul _ _ }

end
end Cx.MapDevissage

/-! ### Scheme base change -/

open CategoryTheory AlgebraicGeometry

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {f : X ⟶ Sp A} {g : Y ⟶ Sp B}

namespace QC

/-- Eligible modules for base change. -/
def Eligible (σ : A →+* B) (f : X ⟶ Sp A) (M : ModSh X.𝒪) : Prop :=
  M.QC ∧ (σ.Flat ∨ M.FlatOver f)

variable {P : Cx.MapDevissage.{u,v} σ}

/-- Coherent base change over qcqs. -/
theorem cohBC [CompactSpace X] [QuasiSeparatedSpace X]
    (h : IsPullback p g f (Sp.map σ)) (bc : P.ForBC) :
    Comparison p.map𝒪 f.spSections g.spSections (Eligible σ f) P := by
  have over := Scheme.Hom.liesOver_spSections h.w
  refine ⟨over, ?_⟩
  intro M N k hm hk i
  have qn := hk.qc hm.1
  let := M.scalar f.spSections
  let := N.scalar g.spSections
  have hs := k.semilinear_arrow over
  refine (P.goodOpen_top (hs.single i)).mp ?_
  refine mv_binary _ isCompact_univ isQuasiSeparated_univ ?_ (P.goodOpen_sup (hs.single i))
  intro U _ hu
  apply P.good_single bc k.arrow _ hs
  · exact hm.1.acyclicOn hu
  · exact qn.acyclicOn (affine_base_change h hu)
  · exact k.isBC_app_affine h hu (fun x _ => hm.1 x) (fun y _ => hk y)
  · exact hm.2.imp_right (fun hf => hf.flat_sec hm.1 hu)

/-- Flat base change. -/
theorem flatBC [CompactSpace X] [QuasiSeparatedSpace X]
    (h : IsPullback p g f (Sp.map σ)) (flat : σ.Flat) :
    FlatComparison σ p.map𝒪 f.spSections g.spSections ModSh.QC :=
  ((cohBC h (Cx.MapDevissage.forBC_hbc flat)).mono
    (fun _ hm => ⟨hm,.inl flat⟩)).toFlat

variable [CompactSpace X] [QuasiSeparatedSpace X]
  (h : IsPullback p g f (Sp.map σ))

include h

/-- Coherent derived base change. -/
theorem cohRBC :
    Comparison p.map𝒪 f.spSections g.spSections (Eligible σ f)
      (Cx.MapDevissage.rbc σ) :=
  cohBC h (Cx.MapDevissage.forBC_rbc σ)

variable {C : CxSh (TopSite X)} {D : CxSh (TopSite Y)}
  [C.Scalar A] [D.Scalar B]
  {w : ((TopSite.map p.cts).pullCx C).Hom D}

open CxSh.Arrow (ofHom)

/-- Derived base change via terms. No 𝒪-linearity of differentials needed. -/
theorem rbc_terms (b : C.Bounded)
    (hw : ∀ i, MatchPull p.map𝒪 f.spSections g.spSections (Eligible σ f) (w.termMap i)) :
    (ofHom (TopSite.map p.cts) w).rg.RBC σ :=
  (cohRBC h).terms b hw

/-- Derived base change via cohomology sheaves. -/
theorem rbc_cohom (b : C.HBounded) (hs : w.Semilinear σ)
    (hw : ∀ i, MatchPull p.map𝒪 f.spSections g.spSections (Eligible σ f) (w.hCohMap i)) :
    (ofHom (TopSite.map p.cts) w).rg.RBC σ :=
  (cohRBC h).cohom b hs hw

/-- Derived base change for a stupid truncation. -/
theorem rbc_cut (b : C.BoundedAbove)
    (hw : ∀ i, MatchPull p.map𝒪 f.spSections g.spSections (Eligible σ f) (w.termMap i))
    (n : ℤ) :
    ((ofHom (TopSite.map p.cts) w).restrict (CxSh.cut.mapsTo _ n)).rg.RBC σ :=
  (cohRBC h).cut b hw n

end QC
end OAI.NumberTheory.Transcendence
