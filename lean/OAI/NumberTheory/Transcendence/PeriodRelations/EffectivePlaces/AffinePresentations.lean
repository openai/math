module

public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Affine


@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Effective

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Change of coefficients in an affine presentation. -/
@[implicit_reducible] def apMap (P : AP R) (u : R →+* S) : AP S :=
  ⟨P.n, ⟨P.eqns.rels.map (MvPolynomial.map u)⟩⟩

section Coordinates

variable (P : AP R) (Q : AP S)

lemma ap_exists_pt (s : (Sp R).pt T) (a : Fin P.n → T)
    (h : P.eqns.Solves s.toRingHom a) :
    ∃ x : P.obj.X.pt T, P.obj.π.pt x = s ∧ P.atPt x = a := by
  simpa using (P.exists_pt_iff _ _).mpr h

lemma ap_atPt_map (g : P.eqns.Ring →+* Q.eqns.Ring) (x : Q.obj.X.pt T) :
    P.atPt ((Sp.map g).pt x) = fun i => Q.hom x (g (P.eqns.gen i)) := by
  unfold AP.atPt AP.hom
  rw [Sp.map_pt, Sp.toRingHom_pt]
  rfl

lemma ap_over (g : P.eqns.Ring →+* Q.eqns.Ring) (u : R →+* S)
    (h : g.comp P.eqns.base = Q.eqns.base.comp u) :
    Sp.map g ≫ P.obj.π = Q.obj.π ≫ Sp.map u := by
  rw [AP.obj_π, AP.obj_π, ← Sp.map_comp, h, Sp.map_comp]

end Coordinates

section Coefficients

variable (P : AP R) (u : R →+* S)

lemma apMap_solves (v : S →+* T) (a : Fin P.n → T) :
    (apMap P u).eqns.Solves v a ↔ P.eqns.Solves (v.comp u) a := by
  change (∀ p ∈ P.eqns.rels.map (MvPolynomial.map u), MvPolynomial.eval₂ v a p = 0) ↔ _
  simp [Eqns.Solves, MvPolynomial.eval₂_map]

/-- Base change map on coordinate rings. -/
def apCoeff : P.eqns.Ring →+* (apMap P u).eqns.Ring :=
  P.eqns.lift _ _ ((apMap_solves P u _ _).mp (apMap P u).eqns.solves)

lemma apCoeff_base : (apCoeff P u).comp P.eqns.base = (apMap P u).eqns.base.comp u :=
  Eqns.lift_comp_base ..

lemma apCoeff_gen (i) : apCoeff P u (P.eqns.gen i) = (apMap P u).eqns.gen i :=
  Eqns.lift_gen ..

private lemma atPt_apCoeff (x : (apMap P u).obj.X.pt T) :
    P.atPt ((Sp.map (apCoeff P u)).pt x) = (apMap P u).atPt x := by
  rw [ap_atPt_map P (apMap P u)]
  simp only [apCoeff_gen]
  rfl

/-- Base change of an affine presentation. -/
def apCart : SFT.Cart (Sp.map u) (apMap P u).obj P.obj where
  hom := Sp.map (apCoeff P u)
  pb := by
    have w := ap_over P (apMap P u) _ u (apCoeff_base P u)
    apply IsPullback.of_pt w
    · intro T _ x y hg he
      apply (apMap P u).pt_ext he
      rw [← atPt_apCoeff P u x, hg, atPt_apCoeff]
    · intro T _ x s he
      have h := P.atPt_solves x
      rw [he, Sp.map_pt, Sp.toRingHom_pt] at h
      obtain ⟨y, hy, ha⟩ := ap_exists_pt (apMap P u) s _ ((apMap_solves ..).mpr h)
      refine ⟨y, P.pt_ext ?_ ((atPt_apCoeff ..).trans ha), hy⟩
      rw [← Scheme.pt.pt_comp, w, Scheme.pt.pt_comp, hy, ← he]

lemma apCart_atPt (x : (apMap P u).obj.X.pt T) :
    P.atPt ((apCart P u).hom.pt x) = (apMap P u).atPt x :=
  atPt_apCoeff ..

end Coefficients

section Algebra

variable (P Q : AP R)

/-- Morphisms between affine presentations via algebra homomorphisms. -/
def apAlg : (P.obj ⟶ Q.obj) ≃ (Q.eqns.Ring →ₐ[R] P.eqns.Ring) where
  toFun f :=
    { Sp.pre f.hom with
      commutes' := fun r => by
        have h : (Sp.pre f.hom).comp Q.eqns.base = P.eqns.base :=
          Function.LeftInverse.injective Sp.pre_map (by rw [Sp.map_comp, Sp.map_pre]; exact f.over)
        exact DFunLike.congr_fun h r }
  invFun g :=
    ⟨Sp.map g.toRingHom, by
      have h : g.toRingHom.comp Q.eqns.base = P.eqns.base := RingHom.ext g.commutes
      rw [AP.obj_π, ← Sp.map_comp, h]
      rfl⟩
  left_inv f := SFT.Hom.ext (Sp.map_pre _)
  right_inv g := by
    have h := DFunLike.congr_fun (Sp.pre_map g.toRingHom)
    exact AlgHom.ext h

lemma apAlg_hom (f) : Sp.map (apAlg P Q f).toRingHom = f.hom :=
  Sp.map_pre f.hom

/-- Morphism associated to a solution in the coordinate ring. -/
def apArrow (a : Fin Q.n → P.eqns.Ring) (ha : Q.eqns.Solves P.eqns.base a) :
    P.obj ⟶ Q.obj :=
  (apAlg P Q).symm
    { Q.eqns.lift _ _ ha with
      commutes' := fun r => Q.eqns.lift_base _ _ ha r }

lemma apArrow_gen (a ha i) :
    apAlg P Q (apArrow P Q a ha) (Q.eqns.gen i) = a i := by
  rw [apArrow, Equiv.apply_symm_apply]
  exact Eqns.lift_gen _ _ _ ha _

lemma apArrow_atPt (a ha) (x : P.obj.X.pt T) (i) :
    Q.atPt ((apArrow P Q a ha).hom.pt x) i = P.hom x (a i) := by
  rw [← apAlg_hom P Q, ap_atPt_map Q P]
  exact congrArg (P.hom x) (apArrow_gen ..)

end Algebra

section Product

variable (P Q : AP R)

/-- Product of presentations. -/
@[implicit_reducible] def apProd : AP R :=
  ⟨P.n + Q.n, ⟨P.eqns.rels.map (MvPolynomial.rename (Fin.castAdd Q.n)) ++
    Q.eqns.rels.map (MvPolynomial.rename (Fin.natAdd P.n))⟩⟩

lemma apProd_solves (u : R →+* T) (a : Fin (P.n + Q.n) → T) :
    (apProd P Q).eqns.Solves u a ↔
      P.eqns.Solves u (a ∘ Fin.castAdd Q.n) ∧ Q.eqns.Solves u (a ∘ Fin.natAdd P.n) := by
  unfold Eqns.Solves
  dsimp [apProd]
  simp [MvPolynomial.eval₂_rename, or_imp, forall_and]

def apFst : (apProd P Q).obj ⟶ P.obj :=
  apArrow _ _ _ ((apProd_solves P Q _ _).mp (apProd P Q).eqns.solves).1

def apSnd : (apProd P Q).obj ⟶ Q.obj :=
  apArrow _ _ _ ((apProd_solves P Q _ _).mp (apProd P Q).eqns.solves).2

lemma apFst_atPt (x : (apProd P Q).obj.X.pt T) (i) :
    P.atPt ((apFst P Q).hom.pt x) i = (apProd P Q).atPt x (Fin.castAdd Q.n i) :=
  apArrow_atPt ..

lemma apSnd_atPt (x : (apProd P Q).obj.X.pt T) (i) :
    Q.atPt ((apSnd P Q).hom.pt x) i = (apProd P Q).atPt x (Fin.natAdd P.n i) :=
  apArrow_atPt ..

open SFT

private lemma pt_ext (s : (Sp R).pt T) {x y : P.obj.pt s}
    (h : P.atPt x.val = P.atPt y.val) : x = y :=
  Subtype.ext (P.pt_ext (x.property.trans y.property.symm) h)

private lemma pt_solves (s : (Sp R).pt T) (x : P.obj.pt s) :
    P.eqns.Solves s.toRingHom (P.atPt x.val) := by
  simpa only [x.property] using P.atPt_solves x.val

private lemma coord_eq (s : (Sp R).pt T) (z : (apProd P Q).obj.pt s) :
    (apProd P Q).atPt z.val =
      Fin.append (P.atPt ((apFst P Q).pt z).val) (Q.atPt ((apSnd P Q).pt z).val) := by
  funext i
  refine Fin.addCases (m := P.n) (n := Q.n) ?_ ?_ i
  · intro j
    rw [Fin.append_left]
    exact (apFst_atPt ..).symm
  · intro j
    rw [Fin.append_right]
    exact (apSnd_atPt ..).symm

theorem apProd_iso : IsIso (pair (apFst P Q) (apSnd P Q)) := by
  apply Hom.isIso_of_pt
  intro T _ s
  constructor
  · intro z z' h
    have e₁ := congrArg (fst _ _).pt h
    have e₂ := congrArg (snd _ _).pt h
    rw [← pt_comp, ← pt_comp, pair_fst] at e₁
    rw [← pt_comp, ← pt_comp, pair_snd] at e₂
    exact pt_ext _ _ (by rw [coord_eq P Q s z, coord_eq P Q s z', e₁, e₂])
  · intro p
    let x := (fst _ _).pt p
    let y := (snd _ _).pt p
    let a := Fin.append (P.atPt x.val) (Q.atPt y.val)
    have a₁ : a ∘ Fin.castAdd Q.n = P.atPt x.val := funext (Fin.append_left _ _)
    have a₂ : a ∘ Fin.natAdd P.n = Q.atPt y.val := funext (Fin.append_right _ _)
    obtain ⟨z, hz, e⟩ := ap_exists_pt (apProd P Q) s a (by
      rw [apProd_solves, a₁, a₂]
      exact ⟨pt_solves P _ x, pt_solves Q _ y⟩)
    refine ⟨⟨z, hz⟩, prod_pt_ext ?_ ?_⟩
    · rw [← pt_comp, pair_fst]
      exact pt_ext _ _ ((funext (apFst_atPt P Q z)).trans (by rw [e]; exact a₁))
    · rw [← pt_comp, pair_snd]
      exact pt_ext _ _ ((funext (apSnd_atPt P Q z)).trans (by rw [e]; exact a₂))

/-- Comparison isomorphism for `apProd`. -/
def apIsoProd : (apProd P Q).obj ≅ P.obj.prod Q.obj :=
  have := apProd_iso P Q
  asIso (pair (apFst P Q) (apSnd P Q))

lemma apIsoProd_hom : (apIsoProd P Q).hom = pair (apFst P Q) (apSnd P Q) := rfl

end Product

/-! ## Finite presentation -/

private lemma fp (u : R →+* S) :
    LocallyOfFinitePresentation (Sp.map u) ↔ u.FinitePresentation :=
  LocallyOfFinitePresentation.SpecMap_iff (CommRingCat.ofHom u)

instance (P : AP R) : LocallyOfFinitePresentation P.obj.π := by
  rw [AP.obj_π, fp, Eqns.base_eq_algebraMap, RingHom.finitePresentation_algebraMap]
  apply Algebra.FinitePresentation.quotient
  exact Submodule.fg_span (List.finite_toSet _)

variable {A B : Type} [CommRing A] [CommRing B]

private def spIso (e : A ≃+* B) : Sp B ≅ Sp A where
  hom := Sp.map e.toRingHom
  inv := Sp.map e.symm.toRingHom
  hom_inv_id := by
    rw [← Sp.map_comp, ← Sp.map_id]
    congr 1
    ext; exact e.apply_symm_apply _
  inv_hom_id := by
    rw [← Sp.map_comp, ← Sp.map_id]
    congr 1
    ext; exact e.symm_apply_apply _

private lemma of_sp (X : SchFT R) [LocallyOfFinitePresentation X.π] (h : X.X ≅ Sp A) :
    ∃ P : AP R, Nonempty (X ≅ P.obj) := by
  let ρ := Sp.pre (h.inv ≫ X.π)
  have hρ : Sp.map ρ = h.inv ≫ X.π := Sp.map_pre _
  let := ρ.toAlgebra
  have : Algebra.FinitePresentation R A := by
    rw [← RingHom.finitePresentation_algebraMap]
    change ρ.FinitePresentation
    rw [← fp, hρ]
    infer_instance
  obtain ⟨P, ⟨e⟩⟩ := AP.exists_algEquiv R A
  refine ⟨P, ⟨SFT.isoMk (h ≪≫ spIso e.toRingEquiv) ?_⟩⟩
  change (h.hom ≫ Sp.map e.toRingEquiv.toRingHom) ≫ Sp.map P.eqns.base = _
  have : e.toRingEquiv.toRingHom.comp P.eqns.base = ρ := RingHom.ext e.commutes
  rw [Category.assoc, ← Sp.map_comp, this, hρ, h.hom_inv_id_assoc]

/-- Any affine scheme of finite presentation has an explicit presentation. -/
lemma exists_ap (X : SchFT R) [LocallyOfFinitePresentation X.π] [IsAffine X.X] :
    ∃ P : AP R, Nonempty (X ≅ P.obj) :=
  of_sp X X.X.isoSpec

end OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces
