module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManinBundle
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.BettiMarking
import OAI.NumberTheory.Transcendence.Geo.Katz.FilteredJet

/-!
# Griffiths transversality for Gauss–Manin operators

The filtered jet complex lifts degree-`p` classes through its
quasi-isomorphic projection. Its other projection lands in degree
`p - 1`, giving Griffiths transversality for a smooth diagram of schemes
over a rational principal open.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open CategoryTheory

variable {J : Type} [SmallCategory J]

open AlgebraicGeometry Cell Geo LogFam PeriodRelations.Adelic.Relative.GenericFiber

variable {R : Type} [CommRing R] (W : Cell J) (F : J ⥤ SchFT R) (i : ℤ)

private lemma mem_range_iff_of_surjective_of_injective {S T S' T' : Type*} (f : S → S') (g : T → T')
    (sur : Function.Surjective f) (inj : Function.Injective g)
    (l : S → T) (r : S' → T') (comm : ∀ s, g (l s) = r (f s))
    (t : T) :
    t ∈ Set.range l ↔ g t ∈ Set.range r := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (comm x).symm⟩
  · rintro ⟨y, h⟩
    obtain ⟨x, rfl⟩ := sur y
    exact ⟨x, inj ((comm x).trans h)⟩

def diagramFiltrationRange (p : ℤ) :=
  Set.range ((W.cohNat ((Ninc R p).whisker F.op)).H i)

section
attribute [local irreducible] DiffSpace.derived DiffSpace.derivedF

lemma mem_deRhamFiltration_iff (p : ℤ) (s) :
    s ∈ deRhamFiltration (W.map F) i p ↔ W.mapN F i s ∈ diagramFiltrationRange W F i p :=
  mem_range_iff_of_surjective_of_injective _ _ (W.HMapEquiv F (NF R p) R i).surjective
    (W.HMapEquiv F (N R) R i).injective _ _ (W.HMapEquiv_nat F _ R R (Ninc R p)) s

end

/-! ### Comparison of the filtration on the two cohomology presentations -/

attribute [local irreducible] CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg
private lemma rsections_eq_derived {S : LogSch} (G : J ⥤ LogFam S) : (coeffs G).Rsections = DR G := by
  exact (DiffSpace.deRham.hyper_eval (spaces G)).symm
private lemma cut_rsections_eq_derivedF {S : LogSch} (G : J ⥤ LogFam S) (p : ℤ) :
    ((coeffs G).cut p).cx.Rsections = (DiffSpace.derivedF p).eval (spaces G) := by
  exact ((DiffSpace.formDegree p).sh.hyper_eval (spaces G)).symm
private lemma derivedF_reindex (p : ℤ) :
    (DiffSpace.derivedF p).eval (spaces (F ⋙ ofSFT (Sp R))) = F.op ⋙ NF R p := by rfl

set_option maxHeartbeats 150000 in
private lemma incF_eval_eq_cut_rg {S : LogSch} (G : J ⥤ LogFam S) (p : ℤ) :
    (DiffSpace.incF p).eval (spaces G) = ((coeffs G).cut p).ι.rg :=
  (DiffSpace.formDegree p).ι.hyper_eval (spaces G)

private lemma incF_eval_reindex (p : ℤ) :
    ((Ninc R p).whisker F.op) = (DiffSpace.incF p).eval (F ⋙ naiveSpaces R) :=
  ((DiffSpace.incF p).eval_reindex (naiveSpaces R) F).symm

private lemma eval_heq {P Q : DiffSpace.Theory} (u : DiffSpace.TheoryMap P Q)
    {X Y : J ⥤ DiffSpace} (h : X = Y) : HEq (u.eval X) (u.eval Y) := by
  subst Y
  rfl

private lemma spaces_ofSFT :
    F ⋙ naiveSpaces R = spaces (F ⋙ ofSFT (Sp R)) := rfl

private lemma filtered_inclusion_heq (p : ℤ) :
    HEq ((Ninc R p).whisker F.op) (((coeffs (F ⋙ ofSFT (Sp R))).cut p).ι.rg) := by
  exact (heq_of_eq (incF_eval_reindex F p)).trans
    ((eval_heq (DiffSpace.incF p) (spaces_ofSFT F)).trans
      (heq_of_eq (incF_eval_eq_cut_rg (F ⋙ ofSFT (Sp R)) p)))

private lemma cohomology_range_heq {A A' B B' : Jᵒᵖ ⥤ Cx} {f : Cx.NatX A B}
    {g : Cx.NatX A' B'} (hA : A = A') (hB : B = B') (h : HEq f g) :
    HEq (Set.range ((W.cohNat f).H i)) (Set.range ((W.cohNat g).H i)) := by
  subst A' B'
  cases h
  rfl

private lemma filtered_cohomology_range_heq (p : ℤ) :
    HEq (Set.range ((W.cohNat ((Ninc R p).whisker F.op)).H i))
      (Set.range (((coeffs (F ⋙ ofSFT (Sp R))).cut p).ι.hcell W i)) := by
  apply cohomology_range_heq W i
  · exact (derivedF_reindex F p).symm.trans
      (cut_rsections_eq_derivedF (F ⋙ ofSFT (Sp R)) p).symm
  · exact (DR_pre (ofSFT (Sp R)) F).symm.trans (rsections_eq_derived (F ⋙ ofSFT (Sp R))).symm
  · exact filtered_inclusion_heq F p

universe u

private lemma mem_of_heq {V V' : Type u} (e : V = V') {x : V} {x' : V'}
    {s : Set V} {s' : Set V'} (hx : HEq x x') (hs : HEq s s') :
    x ∈ s ↔ x' ∈ s' := by
  subst V'
  cases hx
  cases hs
  rfl

private lemma hcoeff_apply_heq {S : LogSch} (G : J ⥤ LogFam S) {K : Type} [CommRing K]
    (α : K →+* S.X.𝒪.Sections) (x : LogFam.hcell G W i) :
    HEq x (hcoeff G α W i x) := by rfl

open LogSch

/-- The identification with coefficient cohomology preserves the Hodge filtration. -/
private lemma mem_comparison_filtration (p : ℤ) (x : LogFam.hcell (F ⋙ ofSFT (Sp R)) W i) :
    x ∈ Set.range ((W.cohNat ((Ninc R p).whisker F.op)).H i) ↔
      hcoeff (F ⋙ ofSFT (Sp R)) (spScalars R) W i x ∈
      Set.range (((coeffs (F ⋙ ofSFT (Sp R))).cut p).ι.hcell W i) := by
  -- These two cohomology presentations have the same derived cochain complex.
  have ambient : LogFam.hcell (F ⋙ ofSFT (Sp R)) W i =
      (coeffs (F ⋙ ofSFT (Sp R))).hcell W i :=
    congrArg (fun G => (W.coh G).H i) (rsections_eq_derived (F ⋙ ofSFT (Sp R))).symm
  exact mem_of_heq (congrArg (fun A : AddCommGrpCat => (A : Type)) ambient)
    (hcoeff_apply_heq W i (F ⋙ ofSFT (Sp R)) (spScalars R) x)
    (filtered_cohomology_range_heq W F i p)

/-- The Gauss–Manin operator along a coordinate axis lowers the Hodge filtration by one. -/
public theorem coordinateAxis_lowersFiltration (sm : ∀ j, Smooth (F.obj j).π)
    (a : Axis R) (p : ℤ) {s : (W.map F).HN i} (h : s ∈ deRhamFiltration (W.map F) i p) :
    a.op W F i s ∈ deRhamFiltration (W.map F) i (p - 1) := by
  have hx : W.mapN F i s ∈ diagramFiltrationRange W F i p :=
    (mem_deRhamFiltration_iff W F i p s).mp h
  have hy := (mem_comparison_filtration W F i p (W.mapN F i s)).mp hx
  let G := F ⋙ ofSFT (Sp R)
  have ht : LogFam.Transverse G a.proj a.dt := a.transv sm
  have hMaps : Set.MapsTo (LogFam.conn G a.proj a.dt W i)
      (Set.range (((coeffs G).cut p).ι.hcell W i))
      (Set.range (((coeffs G).cut (p - 1)).ι.hcell W i)) :=
    Geo.Katz.FilteredJet.mapsTo_connection p ht.regular W i
  apply (mem_deRhamFiltration_iff W F i (p - 1) (a.op W F i s)).mpr
  rw [Axis.op_eq]
  apply (mem_comparison_filtration W F i (p - 1) _).mpr
  rw [hcoeff_katz]
  exact hMaps hy

end OAI.NumberTheory.Transcendence.IteratedPeriods
