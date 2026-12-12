module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ComponentGeometry
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ConstantFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootSpecialization
import Mathlib.Algebra.MvPolynomial.Funext
import OAI.NumberTheory.Transcendence.Deep.Lisse.EtGalois

/-!
# The simultaneous root equations

They cut out a finite étale algebra, indeed free of the expected
degree. We do the algebra here via the universal property, building
the algebra by tensoring together single adjunctions.

This builds on the proof of the return bounds.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open scoped TensorProduct

section
open Polynomial

variable {R : Type} [CommRing R] [Nontrivial R]

private lemma single_root {p : R[X]} (unit : IsUnit p.leadingCoeff) (sep : p.Separable) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (a : A),
      Module.Free R A ∧ Module.Finite R A ∧ Algebra.Etale R A ∧
      Module.finrank R A = p.natDegree ∧ aeval a p = 0 ∧
      ∀ {S : Type} [CommRing S] [Algebra R S] (x : S), aeval x p = 0 →
        ∃! f : A →ₐ[R] S, f a = x := by
  let u := unit.unit⁻¹
  let q : R[X] := u • p
  have mq : q.Monic := monic_of_isUnit_leadingCoeff_inv_smul _
  have sq : q.Separable := by
    rw [show q = C (u : R) * p from smul_eq_C_mul (u : R)]
    exact sep.unit_mul (IsUnit.map _ u.isUnit)
  have zero {S : Type} [CommRing S] [Algebra R S] (x : S) :
      aeval x q = 0 ↔ aeval x p = 0 := by
    rw [show q = (u : R) • p from rfl, map_smul]
    exact smul_eq_zero_iff_eq u
  let B := AdjoinRoot.powerBasis' mq
  refine ⟨_, _, _, AdjoinRoot.root q, .of_basis B.basis, .of_basis B.basis,
    EtRoot.etale_adjoinRoot q mq sq, ?_,
    (zero _).mp (AdjoinRoot.eval₂_root q), ?_⟩
  · rw [B.finrank]
    exact natDegree_smul_of_smul_regular p (IsSMulRegular.all u)
  · intro S _ _ x hx
    let f := AdjoinRoot.liftAlgHom q (Algebra.ofId R S) x ((zero x).mpr hx)
    have hf : f (AdjoinRoot.root q) = x := AdjoinRoot.liftAlgHom_root ..
    exact ⟨f, hf, fun g hg => AdjoinRoot.algHom_ext (hg.trans hf.symm)⟩

open Algebra.TensorProduct in
private lemma several_roots {ι : Type} (p : ι → R[X])
    (unit : ∀ i, IsUnit (p i).leadingCoeff) (sep : ∀ i, (p i).Separable)
    (s : Finset ι) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (a : ι → A),
      Module.Free R A ∧ Module.Finite R A ∧ Algebra.Etale R A ∧
      Module.finrank R A = ∏ i ∈ s, (p i).natDegree ∧
      (∀ i ∈ s, aeval (a i) (p i) = 0) ∧
      ∀ {S : Type} [CommRing S] [Algebra R S] (x : ι → S),
        (∀ i ∈ s, aeval (x i) (p i) = 0) →
          ∃! f : A →ₐ[R] S, ∀ i ∈ s, f (a i) = x i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨R, _, _, 0, inferInstance, inferInstance, inferInstance, by simp, by simp,
      fun _ _ => ⟨Algebra.ofId .., by simp, fun _ _ => Subsingleton.elim ..⟩⟩
  | @insert i s hi ih =>
    obtain ⟨A, _, _, a, _, _, _, rk, ha, up⟩ := single_root (unit i) (sep i)
    obtain ⟨B, _, _, b, _, _, _, rk', hb, up'⟩ := ih
    let c (j) : A ⊗[R] B :=
      if j = i then includeLeft (S := R) a else includeRight (b j)
    have lc : c i = includeLeft (S := R) a := ite_eq_left rfl
    have rc (j) (hj : j ∈ s) : c j = includeRight (b j) :=
      ite_eq_right (by rintro rfl; contradiction)
    refine ⟨_, _, _, c, inferInstance, inferInstance, .comp R A _, ?_, ?_, ?_⟩
    · rw [Module.finrank_tensorProduct, Finset.prod_insert hi, rk, rk']
    · rw [Finset.forall_mem_insert]
      constructor
      · rw [lc, aeval_algHom, AlgHom.comp_apply, ha, map_zero]
      · intro j hj
        rw [rc j hj, aeval_algHom, AlgHom.comp_apply, hb j hj, map_zero]
    · intro S _ _ x hx
      rw [Finset.forall_mem_insert] at hx
      obtain ⟨f, hf⟩ := (up (x i) hx.1).exists
      obtain ⟨g, hg⟩ := (up' x hx.2).exists
      let F := lift f g (fun _ _ => .all ..)
      have hF : ∀ j ∈ insert i s, F (c j) = x j := by
        rw [Finset.forall_mem_insert]
        refine ⟨?_, fun j hj => ?_⟩
        · rw [lc]
          simpa [F] using hf
        · rw [rc j hj]
          simpa [F] using hg j hj
      refine ⟨F, hF, ?_⟩
      rintro G (hG : ∀ j ∈ insert i s, G (c j) = x j)
      rw [Finset.forall_mem_insert, lc] at hG hF
      apply Algebra.TensorProduct.ext
      · exact (up (x i) hx.1).unique hG.1 hF.1
      · apply (up' x hx.2).unique
        · intro j hj
          simpa only [rc j hj] using! hG.2 j hj
        · intro j hj
          simpa only [rc j hj] using! hF.2 j hj

end

namespace Equations

variable {ι σ : Type} [Fintype ι] {idx : σ → ι}
variable {e : Equations idx}

open MvPolynomial

/-! ## The parameter algebra -/

variable {E R : Type} [Field E] [CommRing R]

section
variable (e E)

lemma aeval_param :
    aeval (e.param E) = IsScalarTower.toAlgHom E (MvPolynomial σ E) (e.U E) :=
  MvPolynomial.algHom_ext fun _ => aeval_X ..

lemma good_map_iff [Algebra E R] {x : σ → R} :
    e.Good x ↔ IsUnit (aeval x (e.D.map (algebraMap ℤ E))) := by
  rw [Good, aeval_map_algebraMap]

lemma good_param : e.Good (e.param E) := by
  rw [good_map_iff e E, aeval_param]
  exact IsLocalization.Away.algebraMap_isUnit _

lemma smooth_U [Finite σ] : Algebra.Smooth E (e.U E) := by
  have : Algebra.Smooth E (MvPolynomial σ E) := {}
  have : Algebra.Etale (MvPolynomial σ E) (e.U E) :=
    .of_isLocalizationAway (e.D.map (algebraMap ℤ E))
  exact .comp E (MvPolynomial σ E) _

end

lemma param_ext [Algebra E R] {f g : e.U E →ₐ[E] R}
    (h : ∀ j, f (e.param E j) = g (e.param E j)) : f = g :=
  IsLocalization.algHom_ext (Submonoid.powers (e.D.map (algebraMap ℤ E)))
    (MvPolynomial.algHom_ext h)

namespace Good

variable (E) [Algebra E R] {x : σ → R}

lemma lift (hx : e.Good x) :
    ∃ f : e.U E →ₐ[E] R, ∀ j, f (e.param E j) = x j := by
  have : IsUnit (aeval x (e.D.map (algebraMap ℤ E))) := by
    rw [aeval_map_algebraMap]
    exact hx
  refine ⟨IsLocalization.Away.liftAlgHom _ this, fun j => ?_⟩
  simp [param, IsLocalization.Away.lift_eq]

variable [Nontrivial R]

lemma ne (hx : e.Good x) : e.D.map (algebraMap ℤ E) ≠ 0 := by
  rw [Good, ← aeval_map_algebraMap E] at hx
  exact ne_zero_of_map hx.ne_zero

lemma regular (hx : e.Good x) :
    Submonoid.powers (e.D.map (algebraMap ℤ E)) ≤ nonZeroDivisors _ :=
  Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (hx.ne E))

lemma domain (hx : e.Good x) : IsDomain (e.U E) :=
  IsLocalization.isDomain_localization (hx.regular E)

lemma geometric [Finite σ] [CharZero E] (hx : e.Good x) : Geometric E (e.U E) := by
  have := hx.domain E
  have := e.smooth_U E
  obtain ⟨y, hy⟩ : ∃ y : σ → E, e.Good y := by
    by_contra! h
    apply hx.ne E
    refine MvPolynomial.funext fun y => ?_
    specialize h y
    rw [Good, ← aeval_map_algebraMap E, aeval_eq_eval, isUnit_iff_ne_zero, not_not] at h
    rw [h, map_zero]
  obtain ⟨f, -⟩ := hy.lift E
  exact (Geometric.of_constants fun a _ => ⟨a, rfl⟩).of_map f

end Good

/-! ## The total cover -/

omit [Fintype ι] in
lemma aeval_poly {A : Type} [CommRing A] [Algebra A R] (i : ι)
    (x : σ → A) (y : R) :
    Polynomial.aeval y (e.poly i x) = e.value i (algebraMap A R ∘ x) y := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, map_poly, eval_poly]

/-- The simultaneous root cover. -/
lemma exists_total (e : Equations idx) (E : Type) [Field E] [Nontrivial (e.U E)] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra E A) (a : ι → A)
      (_ : Algebra (e.U E) A),
      e.Total E a ∧ IsScalarTower E (e.U E) A ∧
      (∀ j, algebraMap (e.U E) A (e.param E j) = a (idx j)) ∧
      Module.Free (e.U E) A ∧ Module.Finite (e.U E) A ∧
      Algebra.Etale (e.U E) A ∧ Module.finrank (e.U E) A = e.degree := by
  have hx := e.good_param E
  obtain ⟨A, _, _, a, fr, fin, et, rk, ha, up⟩ :=
    several_roots _ (fun i => hx.leadingCoeff i) (fun i => hx.separable i) Finset.univ
  let := Algebra.compHom A (algebraMap E (e.U E))
  have tower : IsScalarTower E (e.U E) A := .of_algebraMap_eq' rfl
  have sol : e.Solves (algebraMap (e.U E) A ∘ e.param E) a :=
    ⟨hx.map _, fun i => by rw [← aeval_poly]; exact ha i (Finset.mem_univ i)⟩
  refine ⟨_, _, _, a, _, ⟨by rwa [sol.coord], ?_⟩, tower, congrFun sol.coord.symm, fr, fin, et,
    rk.trans (Finset.prod_congr rfl fun i _ => hx.natDegree i)⟩
  intro R _ _ y hy
  obtain ⟨p, hp⟩ := hy.good.lift E
  let := p.toAlgebra
  have : IsScalarTower E (e.U E) R := .of_algebraMap_eq fun _ => (p.commutes _).symm
  have he : algebraMap (e.U E) R ∘ e.param E = y ∘ idx := funext hp
  obtain ⟨f, hf, huniq⟩ := up y (fun i _ => by rw [aeval_poly, he, hy.value])
  refine ⟨f.restrictScalars E, funext fun i => hf i (Finset.mem_univ i),
    fun g (hg : _ = y) => ?_⟩
  have eq : g.comp (IsScalarTower.toAlgHom E (e.U E) A) = p := by
    apply param_ext
    intro j
    rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, hp]
    exact (congrArg g (congrFun sol.coord.symm j)).trans (congrFun hg _)
  let g' : A →ₐ[e.U E] R := { g with commutes' := DFunLike.congr_fun eq }
  rw [← huniq g' (fun i _ => congrFun hg i)]
  rfl

variable {A : Type} [CommRing A] [Algebra E A] {a : ι → A}

namespace Total

lemma ext [Algebra E R] (ha : e.Total E a) {f g : A →ₐ[E] R}
    (h : f ∘ a = g ∘ a) : f = g :=
  (ha.universal _ (ha.solves.map g.toRingHom)).unique h rfl

lemma equiv [Algebra E R] (ha : e.Total E a) {b : ι → R} (hb : e.Total E b) :
    ∃ f : A ≃ₐ[E] R, f ∘ a = b := by
  obtain ⟨f, hf⟩ := (ha.universal b hb.solves).exists
  obtain ⟨g, hg⟩ := (hb.universal a ha.solves).exists
  refine ⟨AlgEquiv.ofAlgHom f g (hb.ext ?_) (ha.ext ?_), hf⟩
  · exact show f ∘ (g ∘ b) = b by rw [hg, hf]
  · exact show g ∘ (f ∘ a) = a by rw [hf, hg]

lemma baseChange (ha : e.Total E a) (L : Type) [Field L] [Algebra E L] :
    e.Total L (fun i => 1 ⊗ₜ[E] a i : ι → L ⊗[E] A) where
  solves := ha.solves.map (S := L ⊗[E] A) Algebra.TensorProduct.includeRight.toRingHom
  universal {R} _ _ b hb := by
    let := Algebra.compHom R (algebraMap E L)
    have : IsScalarTower E L R := .of_algebraMap_eq' rfl
    obtain ⟨f, hf, hu⟩ := ha.universal b hb
    obtain ⟨g, rfl⟩ := (AlgHom.liftEquiv E L A R).symm.surjective f
    exact ⟨g, hf, fun g' hg => (AlgHom.liftEquiv E L A R).symm.injective (hu _ hg)⟩

end Total

variable (e) in
@[expose] noncomputable def den (x : ι → R) : R :=
  aeval (x ∘ idx) e.D

omit [Field E] [Algebra E A] in
lemma map_den (x : ι → R) (φ : R →+* A) : φ (e.den x) = e.den (φ ∘ x) :=
  map_int_aeval ..

lemma divisor_den :
    algebraMap (coordAlg E a) A (e.divisor E a) = e.den a := by
  let c (i) : coordAlg E a := ⟨a i, Algebra.subset_adjoin ⟨_, rfl⟩⟩
  exact map_den c (algebraMap _ _)

/-- Every regular function is a polynomial in coordinates divided
by a power of D. Indeed localizing the coordinate subalgebra already
gives a universal solution. -/
lemma Total.fraction (ha : e.Total E a) (y : A) :
    ∃ (n : ℕ) (P : MvPolynomial ι E), y * e.den a ^ n = aeval a P := by
  let C := coordAlg E a
  let c (i) : C := ⟨a i, Algebra.subset_adjoin ⟨_, rfl⟩⟩
  let d := e.den c
  let S := Localization.Away d
  let j := algebraMap C S
  have hc : e.Solves ((j ∘ c) ∘ idx) (j ∘ c) := by
    refine ⟨?_, fun i => ?_⟩
    · change IsUnit (e.den (j ∘ c))
      rw [← map_den]
      exact IsLocalization.Away.algebraMap_isUnit d
    · rw [Function.comp_assoc, Function.comp_apply, ← map_value]
      have : e.value i (c ∘ idx) (c i) = 0 := by
        apply_fun algebraMap C A
        · rw [map_value, map_zero]
          exact ha.solves.value i
        · exact Subtype.val_injective
      rw [this, map_zero]
  have hd : C.val d = e.den a := map_den c C.val.toRingHom
  have hu : IsUnit (C.val d) := hd.symm ▸ (show IsUnit (e.den a) from ha.solves.good)
  let g : S →ₐ[E] A := IsLocalization.Away.liftAlgHom _ hu
  have gj (x : C) : g (j x) = C.val x := IsLocalization.Away.lift_eq _ hu x
  obtain ⟨f, hf⟩ := (ha.universal _ hc).exists
  have hfg : g.comp f = AlgHom.id E A := ha.ext (by
    change g ∘ (f ∘ a) = a
    rw [hf]
    exact funext fun i => gj (c i))
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj d (f y)
  have hx' : C.val x ∈ (aeval (R := E) a).range := by
    rw [aeval_range]
    exact x.prop
  obtain ⟨P, hP⟩ := hx'
  refine ⟨n, P, ?_⟩
  have hgf : g (f y) = y := DFunLike.congr_fun hfg y
  change aeval a P = _ at hP
  rw [hP, ← hd, ← gj, ← gj, ← hgf, ← map_pow, ← map_mul]
  exact congrArg g hx

omit [Fintype ι] in
lemma dummy (e : Equations idx) (j : σ) :
    e.deg (idx j) = 1 ∧ e.lead (idx j) = 1 ∧ e.res (idx j) = 1 := by
  have h : e.univar (idx j) = Polynomial.X - Polynomial.C (X j) := by
    simp [univar, e.selected]
  simp [deg, lead, res, h]

end Equations

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
