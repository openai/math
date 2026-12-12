module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.GenericFiber
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.RingTheory.RingHom.Etale

/-!
# Polynomial displays

The algebra used both for charts and for lifting smooth presentations.
Over any ring we call a finite family of polynomials with selected pivot
variables a display. We want a universal zero with pivot Jacobian invertible.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Generation

open MvPolynomial Function Algebra

variable {A S T : Type} [CommRing A] [CommRing S] [CommRing T]
  {ι τ : Type} [Fintype τ] [DecidableEq τ]

/-- Relation polynomials and choice of pivot variables. -/
structure Display (A ι τ : Type) [CommRing A] where
  rel : τ → MvPolynomial ι A
  pivot : τ → ι
  inj : Injective pivot

namespace Display

variable (d : Display A ι τ)

/-- Jacobian matrix (columns indexed by equations). -/
def mat : Matrix τ τ (MvPolynomial ι A) :=
  .of fun i j ↦ pderiv (d.pivot i) (d.rel j)

def jac : MvPolynomial ι A := d.mat.det

def Point (x : MvPolynomial ι A →+* S) : Prop :=
  (∀ j, x (d.rel j) = 0) ∧ IsUnit (x d.jac)

theorem Point.comp {d : Display A ι τ} {x : MvPolynomial ι A →+* S} (h : d.Point x) (f : S →+* T) :
    d.Point (f.comp x) :=
  ⟨fun j => by rw [RingHom.comp_apply,h.1,map_zero], h.2.map f⟩

structure Represents (x : MvPolynomial ι A →+* S) : Prop where
  point : d.Point x
  lift {T : Type} [CommRing T] (y : MvPolynomial ι A →+* T) (h : d.Point y) :
    ∃ f : S →+* T, f.comp x = y
  unique {T : Type} [CommRing T] {f g : S →+* T} : f.comp x = g.comp x → f = g

/-! Base change and promotion of points -/

def changeBase (φ : A →+* S) : Display S ι τ where
  rel j := map φ (d.rel j)
  pivot := d.pivot
  inj := d.inj

@[simp] theorem jac_changeBase (φ : A →+* S) :
    (d.changeBase φ).jac = map φ d.jac := by
  unfold jac
  rw [RingHom.map_det]
  congr 1
  ext i j : 1
  simp [mat,changeBase,pderiv_map]

theorem point_changeBase (φ : A →+* S) (x : MvPolynomial ι S →+* T) :
    (d.changeBase φ).Point x ↔ d.Point (x.comp (map φ)) := by
  unfold Point; rw [jac_changeBase]; rfl

variable {B : Type} [CommRing B]

theorem polynomial_square (φ : A →+* B) :
    RSq (C (σ := ι)) φ (map φ) C where
  sq := by ext; simp
  lift x y e :=
    ⟨eval₂Hom y (x ∘ X), ringHom_ext
      (fun a => by simpa using RingHom.congr_fun e.symm a) (fun i => by simp), by ext; simp⟩
  uniq h k := ringHom_ext (RingHom.congr_fun k)
    (fun i => by simpa using RingHom.congr_fun h (X i))

theorem square (φ : A →+* B)
    {x : MvPolynomial ι A →+* S} {y : MvPolynomial ι B →+* T}
    (hx : d.Represents x) (hy : (d.changeBase φ).Represents y) :
    ∃ g : S →+* T, g.comp x = y.comp (map φ) ∧ RSq (x.comp C) φ g (y.comp C) := by
  obtain ⟨g,eg⟩ := hx.lift _ ((point_changeBase ..).mp hy.point)
  have s := polynomial_square (ι := ι) φ
  refine ⟨g,eg,?_,?_,?_⟩
  · rw [← RingHom.comp_assoc,eg,RingHom.comp_assoc,s.sq,RingHom.comp_assoc]
  · intro U _ a b e
    obtain ⟨z,e₁,e₂⟩ := s.lift (a.comp x) b (by rw [RingHom.comp_assoc,e])
    obtain ⟨c,rfl⟩ := hy.lift z ((point_changeBase ..).mpr (by rw [e₁]; exact hx.point.comp a))
    refine ⟨c,hx.unique ?_,e₂⟩
    rwa [RingHom.comp_assoc,eg,← RingHom.comp_assoc]
  · intro U _ f f' h k
    refine hy.unique (s.uniq ?_ k)
    simp only [RingHom.comp_assoc, ← eg]
    rw [← RingHom.comp_assoc,h,RingHom.comp_assoc]

omit [Fintype τ] [DecidableEq τ] in
theorem descend (d' : Display B ι τ) (φ : A →+* B)
    (h : ∀ j, d'.rel j ∈ (map φ).range) : ∃ d : Display A ι τ, d.changeBase φ = d' := by
  choose f hf using h
  exact ⟨⟨f,d'.pivot,d'.inj⟩, congrArg (fun rel => Display.mk rel d'.pivot d'.inj) (funext hf)⟩

section Presentation

variable [Algebra A S]

def fromPre (D : PreSubmersivePresentation A S ι τ) : Display A ι τ :=
  ⟨D.relation,D.map,D.map_inj⟩

def evalPre (D : PreSubmersivePresentation A S ι τ) : MvPolynomial ι A →+* S :=
  algebraMap D.Ring S

theorem evalPre_jac (D : PreSubmersivePresentation A S ι τ) :
    evalPre D (fromPre D).jac = D.jacobian := by
  rw [D.jacobian_eq_jacobiMatrix_det]
  change _ = evalPre D _
  unfold jac
  congr 2
  ext i j : 1
  rw [D.jacobiMatrix_apply]
  rfl

theorem of_submersive (P : SubmersivePresentation A S ι τ) :
    ∃ (d : Display A ι τ) (x : MvPolynomial ι A →+* S),
      d.Represents x ∧ Surjective x ∧ x.comp C = algebraMap A S := by
  let d := fromPre P.toPreSubmersivePresentation
  let x := evalPre P.toPreSubmersivePresentation
  have hs : Surjective x := P.algebraMap_surjective
  have e : Ideal.span (Set.range d.rel) = RingHom.ker x := P.span_range_relation_eq_ker
  refine ⟨d,x,⟨⟨fun i => ?_, ?_⟩,?_,(RingHom.cancel_right hs).mp⟩,hs,?_⟩
  · exact RingHom.mem_ker.mp (e ▸ Ideal.subset_span ⟨i,rfl⟩)
  · unfold x d; rw [evalPre_jac]; exact P.jacobian_isUnit
  · intro T _ y h
    have hk : RingHom.ker x ≤ RingHom.ker y := by
      rw [← e, Ideal.span_le]
      rintro _ ⟨i,rfl⟩; exact h.1 i
    exact ⟨_, x.liftOfSurjective_comp hs ⟨y,hk⟩⟩
  · ext a
    exact (P.algebraMap_apply _).trans (aeval_C ..)

end Presentation

section Realization

variable [Finite ι]

open PreSubmersivePresentation

omit [DecidableEq τ] in
private theorem realize_pre
    [Algebra A S] (D : PreSubmersivePresentation A S ι τ) :
    let W := Localization.Away D.jacobian
    Algebra.Smooth A W ∧ (Nat.card ι - Nat.card τ = 0 → Algebra.Etale A W) := by
  intro W
  let L := localizationAway W D.jacobian
  have hu := IsLocalization.Away.algebraMap_isUnit (S := W) D.jacobian
  let P : SubmersivePresentation A W _ _ :=
    ⟨L.comp D, by rw [comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def,
                       localizationAway_jacobian]; exact hu.mul hu⟩
  refine ⟨?_,?_⟩
  · have := P.isStandardSmooth; infer_instance
  · intro h
    rw [Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero]
    apply P.isStandardSmoothOfRelativeDimension
    simp [Presentation.dimension,Nat.add_sub_add_left] at h ⊢
    exact h

private theorem realize_pre' [Algebra A S] (D : PreSubmersivePresentation A S ι τ) :
    ∃ (W : Type) (_ : CommRing W) (x : MvPolynomial ι A →+* W),
      (fromPre D).Represents x ∧ (x.comp C).Smooth ∧
      (Nat.card ι - Nat.card τ = 0 → (x.comp C).Etale) := by
  let W := Localization.Away D.jacobian
  let x := evalPre D
  have hs : Surjective x := D.algebraMap_surjective
  have e : Ideal.span (Set.range (fromPre D).rel) = RingHom.ker x :=
    D.span_range_relation_eq_ker
  refine ⟨W,inferInstance,(algebraMap S W).comp x,⟨⟨fun i => ?_,?_⟩,?_,?_⟩,?_⟩
  · rw [RingHom.comp_apply, show x _ = 0 from RingHom.mem_ker.mp
      (e ▸ Ideal.subset_span ⟨i,rfl⟩),map_zero]
  · rw [RingHom.comp_apply,evalPre_jac]
    exact IsLocalization.Away.algebraMap_isUnit _
  · intro T _ y h
    have hk : RingHom.ker x ≤ RingHom.ker y := by
      rw [← e, Ideal.span_le]
      rintro _ ⟨i,rfl⟩; exact h.1 i
    obtain ⟨f,rfl⟩ : ∃ f : S →+* T, f.comp x = y := ⟨_, x.liftOfSurjective_comp hs ⟨y,hk⟩⟩
    have u := h.2
    rw [RingHom.comp_apply,evalPre_jac] at u
    exact ⟨IsLocalization.Away.lift _ u, RingHom.ext fun _ => IsLocalization.Away.lift_eq _ u _⟩
  · intro T _ f g h
    exact IsLocalization.ringHom_ext (Submonoid.powers D.jacobian)
      ((RingHom.cancel_right hs).mp h)
  · have ex : x.comp C = algebraMap A S :=
      RingHom.ext fun _ => (D.algebraMap_apply _).trans (aeval_C ..)
    rw [RingHom.comp_assoc,ex,← IsScalarTower.algebraMap_eq,
        RingHom.smooth_algebraMap,RingHom.etale_algebraMap]
    exact realize_pre D

theorem realize :
    ∃ (W : Type) (_ : CommRing W) (x : MvPolynomial ι A →+* W),
      d.Represents x ∧ (x.comp C).Smooth ∧
      (Nat.card ι - Nat.card τ = 0 → (x.comp C).Etale) :=
  realize_pre' (naive (v := d.rel) d.pivot d.inj)

end Realization

theorem lift_etale {φ : A →+* B} (hφ : Surjective φ) {f : B →+* T} (hf : f.Etale) :
    ∃ (S : Type) (_ : CommRing S) (a : A →+* S) (b : S →+* T),
      a.Etale ∧ RSq a φ b f := by
  classical
  let := f.toAlgebra
  have h : Algebra.Etale B T := hf
  obtain ⟨ι,τ,_,_,P,hP⟩ :=
    (Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp h).out
  let := Fintype.ofFinite τ
  obtain ⟨e,y,hy,-,fy⟩ := of_submersive P
  obtain ⟨d,rfl⟩ := descend e φ (fun _ => map_surjective φ hφ _)
  obtain ⟨S,_,x,hx,-,et⟩ := d.realize
  obtain ⟨b,-,sq⟩ := d.square φ hx hy
  rw [fy] at sq
  exact ⟨S,_,_,b,et hP,sq⟩

end Display

namespace Display

variable {K : Type} [Field K]

section Affine

/-- Diagonal-affine substitution, polynomial pullback. -/
def aff (a b : ι → K) : MvPolynomial ι K →+* MvPolynomial ι K :=
  eval₂Hom C fun i => C (a i) * X i + C (b i)

variable (a b : ι → K)

@[simp] theorem aff_C (k) : aff a b (C k) = C k := eval₂Hom_C ..
@[simp] theorem aff_X (i) : aff a b (X i) = C (a i) * X i + C (b i) := by simp [aff]

theorem aff_bijective (ha : ∀ i, a i ≠ 0) : Bijective (aff a b) := by
  let ψ := aff (fun i => (a i)⁻¹) (fun i => -((a i)⁻¹ * b i))
  have e (i) : C (σ := ι) (a i) * C (a i)⁻¹ = 1 := by
    rw [← map_mul,mul_inv_cancel₀ (ha i),map_one]
  have l : ψ.comp (aff a b) = RingHom.id _ := by
    ext k
    · simp [ψ]
    · simp only [ψ,RingHom.comp_apply,RingHom.id_apply,aff_X,aff_C,map_add,map_mul,map_neg]
      rw [mul_add, mul_neg, ← mul_assoc, e, ← mul_assoc, e]
      simp
  have r : (aff a b).comp ψ = RingHom.id _ := by
    ext k
    · simp [ψ]
    · simp only [ψ,RingHom.comp_apply,RingHom.id_apply,aff_X,aff_C,map_add,map_mul,map_neg]
      rw [mul_add, ← mul_assoc, mul_comm (C (a k)⁻¹) (C (a k)), e]
      simp
  exact ⟨(show LeftInverse ψ _ from RingHom.congr_fun l).injective,
    fun z => ⟨ψ z,RingHom.congr_fun r z⟩⟩

theorem pderiv_aff (i) (f) :
    pderiv i (aff a b f) = C (a i) * aff a b (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add _ _ hx hy => simp [hx,hy,mul_add]
  | mul_X x j ih =>
    rw [map_mul,pderiv_mul,ih,aff_X,pderiv_mul]
    by_cases h : i = j
    · subst j; simp; ring
    · simp [pderiv_X, Ne.symm h]; rw [mul_assoc]

variable (d : Display K ι τ)

def subst : Display K ι τ :=
  { d with rel := fun j => aff a b (d.rel j) }

omit [Fintype τ] [DecidableEq τ] in
theorem pderiv_subst (i j) :
    pderiv i ((d.subst a b).rel j) = C (a i) * aff a b (pderiv i (d.rel j)) :=
  pderiv_aff ..

theorem jac_subst :
    (d.subst a b).jac = (∏ j, C (a (d.pivot j))) * aff a b d.jac := by
  have h : (d.subst a b).mat =
      Matrix.diagonal (C ∘ a ∘ d.pivot) * (aff a b).mapMatrix d.mat := by
    ext i j : 1
    simpa [mat,subst] using d.pderiv_subst a b (d.pivot i) j
  rw [jac,jac,h,Matrix.det_mul,Matrix.det_diagonal,RingHom.map_det]
  rfl

theorem point_subst (ha : ∀ i, a i ≠ 0) (x : MvPolynomial ι K →+* S) :
    (d.subst a b).Point x ↔ d.Point (x.comp (aff a b)) := by
  have hu : IsUnit (∏ j, C (σ := ι) (a (d.pivot j))) :=
    by rw [← map_prod]; exact (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun _ _ => ha _))).map C
  unfold Point
  rw [d.jac_subst,map_mul,IsUnit.mul_iff, and_iff_right (hu.map x)]
  rfl

theorem Represents.subst (ha : ∀ i, a i ≠ 0)
    {x : MvPolynomial ι K →+* S} (h : d.Represents x) :
    ∃ y, (d.subst a b).Represents y ∧ y.comp (aff a b) = x := by
  let e := RingEquiv.ofBijective _ (aff_bijective a b ha)
  let y := x.comp e.symm.toRingHom
  have eq : y.comp (aff a b) = x := RingHom.ext fun z => congrArg x (e.symm_apply_apply z)
  refine ⟨y,⟨?_,?_,?_⟩,eq⟩
  · rw [d.point_subst a b ha,eq]
    exact h.point
  · intro T _ z hz
    obtain ⟨f,hf⟩ := h.lift _ ((d.point_subst a b ha _).mp hz)
    exact ⟨f,(RingHom.cancel_right (aff_bijective a b ha).2).mp
      (by rw [RingHom.comp_assoc,eq,hf])⟩
  · intro T _ f g hfg
    apply h.unique
    rw [← eq,← RingHom.comp_assoc,hfg,RingHom.comp_assoc]

end Affine

section MixedSite

variable (d : Display A ι τ) (M : Matrix τ τ A)

def mix : Display A ι τ :=
  { d with rel := fun j => ∑ i, d.rel i * C (M i j) }

theorem mat_mix : (d.mix M).mat = d.mat * C.mapMatrix M := by
  ext i j : 1
  simp [mat,mix,Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

theorem point_mix (hm : IsUnit M) (x : MvPolynomial ι A →+* S) :
    (d.mix M).Point x ↔ d.Point x := by
  have hdm := (Matrix.isUnit_iff_isUnit_det M).mp hm
  unfold Point jac
  rw [mat_mix,Matrix.det_mul,← RingHom.map_det,map_mul,
    IsUnit.mul_iff,and_iff_left ((hdm.map C).map x)]
  have hz : (x ∘ (d.mix M).rel) =
      Matrix.vecMul (x ∘ d.rel) ((x.comp C).mapMatrix M) := by
    ext j
    simp [mix,Matrix.vecMul,dotProduct]
  have hi := Matrix.vecMul_injective_of_isUnit (hm.map (x.comp C).mapMatrix)
  refine and_congr ?_ Iff.rfl
  simpa only [funext_iff, Function.comp_apply, Pi.zero_apply] using
    show x ∘ (d.mix M).rel = 0 ↔ x ∘ d.rel = 0 by
      rw [hz, hi.eq_iff' (Matrix.zero_vecMul _)]

theorem Represents.mix {x : MvPolynomial ι A →+* S} (h : d.Represents x) (hm : IsUnit M) :
    (d.mix M).Represents x :=
  ⟨(d.point_mix M hm x).mpr h.point,
   fun _ hy => h.lift _ ((d.point_mix M hm _).mp hy), h.unique⟩

@[simp] theorem mix_diagonal_rel (f : τ → A) (j) :
    (d.mix (Matrix.diagonal f)).rel j = d.rel j * C (f j) := by
  unfold mix
  dsimp
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun i _ h => by simp [Matrix.diagonal_apply_ne _ h]), Matrix.diagonal_apply_eq]

end MixedSite

end Display

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Generation
