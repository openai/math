module

public import OAI.NumberTheory.Transcendence.Geo.Point.Density
public import Mathlib.Algebra.Polynomial.Basis
public import OAI.NumberTheory.Transcendence.Modularity.EC.Hom

/-! # Two affine charts -/

@[expose] public section
noncomputable section

open WeierstrassCurve Polynomial Module
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace Chart

variable (E : EC R)

/-! ## Standard affine chart -/

abbrev A := E.toAffine.CoordinateRing

abbrev inc : R →+* A E := algebraMap _ _

def x : A E := AdjoinRoot.of _ X
def y : A E := AdjoinRoot.root _



lemma eval_eqn (i : R[X] →+* S) (b : S) :
    eval₂ i b E.toAffine.polynomial = 0 ↔
      (E.map (i.comp C)).toAffine.Equation (i X) b := by
  rw [Affine.equation_iff]
  simp [Affine.polynomial, eval₂_add, eval₂_sub, eval₂_mul,eval₂_pow,toAffine,
    sub_eq_zero, add_mul, add_assoc]

lemma equation : (E.map (inc E)).toAffine.Equation (x E) (y E) :=
  (eval_eqn E _ _).mp (AdjoinRoot.eval₂_root _)

def point : (E.map (inc E)).Pt := (E.map _).aff _ _ (equation E)

lemma aff : (point E).IsAff := isAff_aff ..
lemma px : (point E).x = x E := x_aff ..
lemma py : (point E).y = y E := y_aff ..

lemma exists_map (i : R →+* S) (a b : S) (h : (E.map i).toAffine.Equation a b) :
    ∃ j : A E →+* S, j.comp (inc E) = i ∧ j (x E) = a ∧ j (y E) = b := by
  have e : eval₂ (eval₂RingHom i a) b E.toAffine.polynomial = 0 := by
    rwa [eval_eqn, eval₂RingHom_comp_C, coe_eval₂RingHom,eval₂_X]
  exact ⟨AdjoinRoot.lift _ _ e,
    RingHom.ext fun r => (AdjoinRoot.lift_of (x := C r) e).trans (eval₂_C ..),
    (AdjoinRoot.lift_of e).trans (eval₂_X ..), AdjoinRoot.lift_root e⟩

@[elab_as_elim]
lemma induction_aff {motive : ∀ (i : R →+* S), (E.map i).Pt → Prop}
    (i : R →+* S) (P : (E.map i).Pt) (ha : P.IsAff)
    (map : ∀ j : A E →+* S, motive (j.comp (inc E)) ((point E).map j)) :
    motive i P := by
  obtain ⟨j,rfl,hx,hy⟩ := exists_map E i _ _ ha.eqn
  have : P = (point E).map j := ha.ext ((aff E).map j)
    (((aff E).x_map j).trans ((congrArg j (px E)).trans hx)).symm
    (((aff E).y_map j).trans ((congrArg j (py E)).trans hy)).symm
  exact this.symm ▸ map j

lemma ring_ext {f g : A E →+* S} (hc : f.comp (inc E) = g.comp (inc E))
    (hx : f (x E) = g (x E)) (hy : f (y E) = g (y E)) :
    f = g :=
  AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (RingHom.congr_fun hc) hx) hy


abbrev Index := ℕ × Fin 2

def weight (i : Index) := 2 * i.1 + 3 * (i.2 : ℕ)

lemma weight_injective : Function.Injective weight := by
  rintro ⟨_,_⟩ ⟨_,_⟩ h
  simp [weight] at *
  omega

def basis : Basis Index R (A E) :=
  (basisMonomials R).smulTower (Affine.CoordinateRing.basis E.toAffine)

lemma basis_apply (i) :
    basis E i = x E ^ i.1 * y E ^ (i.2 : ℕ) := by
  rw [basis,Basis.smulTower_apply,Affine.CoordinateRing.basis_apply,Algebra.smul_def,
    coe_basisMonomials]
  dsimp only
  rw [← X_pow_eq_monomial, map_pow]
  rfl

@[simp] lemma basis_zero : basis E (0,0) = 1 := by simp [basis_apply]
@[simp] lemma basis_x : basis E (1,0) = x E := by simp [basis_apply]
@[simp] lemma basis_y : basis E (0,1) = y E := by simp [basis_apply]

end Chart


/-! ## Infinity chart -/

open Projective

namespace Pt

open PSpace

variable {E : EC R}

def AtY (P : E.Pt) : Prop := InChart P.val 1
def t (P : E.Pt) : R := normVec 1 P.val 0
def z (P : E.Pt) : R := normVec 1 P.val 2

variable {P Q : E.Pt}

lemma AtY.chart (h : P.AtY) : InChart P.val 1 := h

lemma AtY.rep (h : P.AtY) : P.Rep ![P.t,1,P.z] := by
  rw [t,z, ← h.chart.normVec_self,fin3_def]
  exact h.chart.rep

lemma rep_y {b c : R} : P.Rep ![b,1,c] ↔ P.AtY ∧ P.t = b ∧ P.z = c := by
  constructor
  · intro h
    have ha : P.AtY := h.plane.inChart_iff.mpr isUnit_one
    exact ⟨ha, (one_mul _).symm.trans (h.plane.mul_normVec ha 0),
      (one_mul _).symm.trans (h.plane.mul_normVec ha 2)⟩
  · rintro ⟨h,rfl,rfl⟩; exact h.rep

@[simp] lemma atY_zero : (0 : E.Pt).AtY := (rep_y.mp rep_zero).1
@[simp] lemma t_zero : (0 : E.Pt).t = 0 := (rep_y.mp rep_zero).2.1
@[simp] lemma z_zero : (0 : E.Pt).z = 0 := (rep_y.mp rep_zero).2.2

lemma AtY.ext (hP : P.AtY) (hQ : Q.AtY) (ht : P.t = Q.t) (hz : P.z = Q.z) :
    P = Q :=
  hP.rep.unique (by rw [ht,hz]; exact hQ.rep)


lemma AtY.eq_zero (h : P.AtY) : P = 0 ↔ P.t = 0 ∧ P.z = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨ht,hz⟩
    exact h.ext atY_zero (by rw [ht,t_zero]) (by rw [hz,z_zero])

lemma AtY.aff_iff (h : P.AtY) : P.IsAff ↔ IsUnit P.z :=
  h.rep.isAff_iff

lemma AtY.z_mul_x (h : P.AtY) (ha : P.IsAff) : P.z * P.x = P.t :=
  h.rep.plane.mul_normVec ha 0

lemma AtY.z_mul_y (h : P.AtY) (ha : P.IsAff) : P.z * P.y = 1 :=
  h.rep.plane.mul_normVec ha 1

lemma AtY.map (h : P.AtY) (f : R →+* S) : (P.map f).AtY := h.chart.map f

lemma AtY.t_map (h : P.AtY) (f : R →+* S) :
    (P.map f).t = f P.t := h.chart.normVec_map _ _

lemma AtY.z_map (h : P.AtY) (f : R →+* S) :
    (P.map f).z = f P.z := h.chart.normVec_map _ _

lemma atY_map_iff [IsLocalRing R] (f : R →+* S) [IsLocalHom f] :
    (P.map f).AtY ↔ P.AtY := by
  obtain ⟨v,hv⟩ := P.exists_rep
  unfold AtY
  rw [(hv.map f).plane.inChart_iff,hv.plane.inChart_iff]
  exact isUnit_map_iff _ _

lemma atY_of_not [IsLocalRing R] (h : ¬ P.IsAff) : P.AtY := by
  rw [isAff_residue,not_ne_iff] at h
  rw [← atY_map_iff (IsLocalRing.residue R), h]
  exact atY_zero


def u (P : E.Pt) : R :=
  1 + E.a₁ * P.t + E.a₃ * P.z -
    (E.a₂ * P.t^2 + E.a₄ * P.t * P.z + E.a₆ * P.z^2)

@[simp] lemma u_zero : (0 : E.Pt).u = 1 := by simp [u]

lemma AtY.u_map (h : P.AtY) (f : R →+* S) :
    (P.map f).u = f P.u := by simp [u,h.t_map,h.z_map]

lemma AtY.t_cube (h : P.AtY) : P.t ^ 3 = P.z * P.u := by
  have e := h.rep.eqn
  simp [Equation, eval_polynomial, toProjective] at e
  unfold u
  linear_combination -e

lemma AtY.t_pow_x (h : P.AtY) (ha : P.IsAff) : P.t ^ 2 * P.x = P.u := by
  apply (h.aff_iff.mp ha).mul_right_inj.mp
  linear_combination P.t ^ 2 * h.z_mul_x ha + h.t_cube

lemma AtY.t_pow_y (h : P.AtY) (ha : P.IsAff) : P.t ^ 3 * P.y = P.u := by
  rw [h.t_cube, mul_right_comm, h.z_mul_y ha, one_mul]

lemma unit_of_not [IsLocalRing R] (h : ¬ P.IsAff) : IsUnit P.u := by
  have hy := atY_of_not h
  rw [isAff_residue,not_ne_iff] at h
  rw [← isUnit_map_iff (IsLocalRing.residue R), ← hy.u_map, h, u_zero]
  exact isUnit_one


lemma map_zero_iff [IsLocalRing R] (h : ¬ P.IsAff) (f : R →+* S) :
    P.map f = 0 ↔ f P.t = 0 := by
  have hy := atY_of_not h
  rw [(hy.map _).eq_zero, hy.t_map, hy.z_map, and_iff_left_iff_imp]
  intro ht
  rw [← ((unit_of_not h).map f).mul_left_inj, zero_mul, ← map_mul, ← hy.t_cube,
    map_pow,ht,zero_pow (by decide)]

end Pt

namespace High

variable (E : EC R)

def polynomial : R[X][X] :=
  X ^ 3 + C (C E.a₂ * X) * X ^ 2 + C (C E.a₄ * X ^ 2 - C E.a₁ * X) * X +
    C (C E.a₆ * X ^ 3 - C E.a₃ * X ^ 2 - X)


lemma monic : (polynomial E).Monic := by
  nontriviality R
  unfold polynomial
  rw [add_assoc, add_assoc]
  apply (monic_X_pow 3).add_of_left
  rw [degree_X_pow]
  compute_degree!

lemma eval_eqn (i : R[X] →+* S) (b : S) :
    eval₂ i b (polynomial E) = 0 ↔
      (E.map (i.comp C)).toProjective.Equation ![b,1,i X] := by
  rw [Equation,eval_polynomial]
  simp [polynomial,eval₂_add,eval₂_mul,eval₂_pow,toProjective]
  constructor <;> intro h <;> linear_combination -h

abbrev A := AdjoinRoot (polynomial E)
abbrev inc : R →+* A E := algebraMap _ _
def z : A E := AdjoinRoot.of _ X
def t : A E := AdjoinRoot.root _


lemma regular_z : IsRegular (z E) := by
  have : Free R[X] (A E) := Free.of_basis (AdjoinRoot.powerBasis' (monic E)).basis
  have h : IsLeftRegular (z E) :=
    IsSMulRegular.of_flat (S := A E) (x := (X : R[X])) isRegular_X.1
  exact isLeftRegular_iff_isRegular.mp h

lemma equation : (E.map (inc E)).toProjective.Equation ![t E,1,z E] :=
  (eval_eqn ..).mp (AdjoinRoot.eval₂_root _)

open PSpace in
def point : (E.map (inc E)).Pt :=
  (E.map _).mkPt _ (unimod_of_isUnit (i := 1) isUnit_one) (equation E)

lemma rep : (point E).Rep ![t E,1,z E] :=
  Pt.rep_mkPt _ (PSpace.unimod_of_isUnit (i := 1) isUnit_one) (equation E)

lemma atY : (point E).AtY := (Pt.rep_y.mp (rep E)).1
lemma pt : (point E).t = t E := (Pt.rep_y.mp (rep E)).2.1
lemma pz : (point E).z = z E := (Pt.rep_y.mp (rep E)).2.2

lemma exists_map (i : R →+* S) (a b : S) (h : (E.map i).toProjective.Equation ![b,1,a]) :
    ∃ j : A E →+* S, j.comp (inc E) = i ∧ j (z E) = a ∧ j (t E) = b := by
  have e : eval₂ (eval₂RingHom i a) b (polynomial E) = 0 := by
    rwa [eval_eqn, eval₂RingHom_comp_C, coe_eval₂RingHom,eval₂_X]
  exact ⟨AdjoinRoot.lift _ _ e,
    RingHom.ext fun r => (AdjoinRoot.lift_of (x := C r) e).trans (eval₂_C ..),
    (AdjoinRoot.lift_of e).trans (eval₂_X ..), AdjoinRoot.lift_root e⟩

@[elab_as_elim]
lemma induction_y {motive : ∀ (i : R →+* S), (E.map i).Pt → Prop}
    (i : R →+* S) (P : (E.map i).Pt) (ha : P.AtY)
    (map : ∀ j : A E →+* S, motive (j.comp (inc E)) ((point E).map j)) :
    motive i P := by
  obtain ⟨j,rfl,hx,hy⟩ := exists_map E i _ _ ha.rep.eqn
  have : P = (point E).map j := ha.ext ((atY E).map j)
    (((atY E).t_map j).trans ((congrArg j (pt E)).trans hy)).symm
    (((atY E).z_map j).trans ((congrArg j (pz E)).trans hx)).symm
  exact this.symm ▸ map j

lemma ring_ext {f g : A E →+* S} (hc : f.comp (inc E) = g.comp (inc E))
    (hx : f (z E) = g (z E)) (hy : f (t E) = g (t E)) :
    f = g :=
  AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (RingHom.congr_fun hc) hx) hy



end High

open CategoryTheory
variable (E : EC R)

private lemma open_of {i : Fin 3} {A : Type} [CommRing A] {j : R →+* A}
    (P : (E.map j).Pt) (ha : PSpace.InChart P.val i)
    (hi : ∀ {S : Type} [CommRing S] (f g : A →+* S),
      f.comp j = g.comp j → P.val.map f = P.val.map g → f = g)
    (h : ∀ {S : Type} [CommRing S] (k : R →+* S) (Q : (E.map k).Pt),
      PSpace.InChart Q.val i → ∃ f : A →+* S, (E.lift j P).map f = E.lift k Q) :
    IsOpenImmersion (E.lift j P).hom := by
  let f := (E.lift j P).hom
  let U := E.emb ⁻¹ᵁ PSpace.chart i
  have hU : ⊤ ≤ f ⁻¹ᵁ U := by
    change ⊤ ≤ (E.emb.pt (E.lift j P)).hom ⁻¹ᵁ _
    rwa [emb_lift]


  have he : Set.range f ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x,rfl⟩; exact hU (show x ∈ (⊤ : (Sp A).Opens) from trivial)
  let g := IsOpenImmersion.lift U.ι f he
  have hg : g ≫ U.ι = f := IsOpenImmersion.lift_fac ..
  have : IsIso g := by
    apply g.isIso_of_pt
    intro S _
    constructor
    · intro x y e
      obtain ⟨s,rfl⟩ := Sp.ptEquiv.symm.surjective x
      obtain ⟨t,rfl⟩ := Sp.ptEquiv.symm.surjective y
      apply congrArg
      have q := congrArg U.ι.pt e
      rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, hg] at q
      change (E.lift j P).map s = (E.lift j P).map t at q
      rw [map_lift,map_lift] at q
      apply hi
      · have he := (E.π_lift (s.comp j) (P.map s)).symm.trans
          ((congrArg E.scheme.π.pt q).trans (E.π_lift (t.comp j) (P.map t)))
        exact (Sp.toRingHom_pt _).symm.trans
          ((congrArg Scheme.pt.toRingHom he).trans (Sp.toRingHom_pt _))
      · exact (E.emb_lift (s.comp j) (P.map s)).symm.trans
          ((congrArg E.emb.pt q).trans (E.emb_lift (t.comp j) (P.map t)))
    · intro x
      obtain ⟨k,Q,e⟩ := E.exists_lift (U.ι.pt x)
      obtain ⟨s,hs⟩ := h k Q (by
        rw [← emb_lift, e]
        intro z _
        exact (x.hom z).property)
      refine ⟨Sp.pt s, U.ι.pt_injective ?_⟩
      rw [← Scheme.pt.pt_comp,hg]
      exact hs.trans e
  change IsOpenImmersion f
  rw [← hg]
  infer_instance


namespace Chart

def morph : Sp (A E) ⟶ E.scheme.X := (E.lift _ (point E)).hom

instance : IsOpenImmersion (morph E) := by
  apply open_of E (point E) (i := 2) (aff E)
  · intro S _ f g h e
    apply ring_ext E h
    · rw [← px, ← (aff E).x_map, ← (aff E).x_map]
      exact congrArg (fun v => PSpace.normVec 2 v 0) e
    · rw [← py, ← (aff E).y_map, ← (aff E).y_map]
      exact congrArg (fun v => PSpace.normVec 2 v 1) e
  · intro S _ j Q ha
    refine induction_aff E j Q ha ?_
    exact fun f => ⟨f,E.map_lift ..⟩

lemma mem_of (j : R →+* S) (Q : (E.map j).Pt) (h : Q.IsAff) :
    E.lift j Q ∈ Set.range (morph E).pt := by
  refine induction_aff E j Q h ?_
  exact fun f => ⟨Sp.pt f,E.map_lift ..⟩

end Chart


namespace High

def morph : Sp (A E) ⟶ E.scheme.X := (E.lift _ (point E)).hom

instance : IsOpenImmersion (morph E) := by
  apply open_of E (point E) (i := 1) (atY E)
  · intro S _ f g h e
    apply ring_ext E h
    · rw [← pz, ← (atY E).z_map, ← (atY E).z_map]
      exact congrArg (fun v => PSpace.normVec 1 v 2) e
    · rw [← pt, ← (atY E).t_map, ← (atY E).t_map]
      exact congrArg (fun v => PSpace.normVec 1 v 0) e
  · intro S _ j Q ha
    refine induction_y E j Q ha ?_
    exact fun f => ⟨f,E.map_lift ..⟩

lemma mem_of (j : R →+* S) (Q : (E.map j).Pt) (h : Q.AtY) :
    E.lift j Q ∈ Set.range (morph E).pt := by
  refine induction_y E j Q h ?_
  exact fun f => ⟨Sp.pt f,E.map_lift ..⟩

end High


lemma cover [IsLocalRing S] (x : E.scheme.X.pt S) :
    x ∈ Set.range (Chart.morph E).pt ∨ x ∈ Set.range (High.morph E).pt := by
  obtain ⟨i,Q,rfl⟩ := E.exists_lift x
  by_cases ha : Q.IsAff
  · exact .inl (Chart.mem_of _ _ _ ha)
  · exact .inr (High.mem_of _ _ _ (Pt.atY_of_not ha))

open High in
instance : IsSchemeTheoreticallyDominant (Chart.morph E) := by
  let f := Chart.morph E
  obtain ⟨g,hg⟩ : ∃ g, g ≫ f.imageι = morph E := by
    let i := algebraMap (A E) (Localization.Away (z E))
    have : IsSchemeTheoreticallyDominant (Sp.map i) :=
      dense_specMap _ (IsLocalization.injective _ (Submonoid.powers_le.mpr
        (isRegular_iff_mem_nonZeroDivisors.mp (regular_z E))))
    have ha : ((point E).map i).IsAff := by
      rw [((atY E).map i).aff_iff, (atY E).z_map, pz]
      exact IsLocalization.Away.algebraMap_isUnit _
    obtain ⟨x,e⟩ : (E.lift _ (point E)).map i ∈ Set.range f.pt := by
      rw [map_lift]
      exact Chart.mem_of _ _ _ ha
    exact IsSchemeTheoreticallyDominant.exists_lift (Sp.map i) _ (x.hom ≫ f.toImage) _
      (by rw [Category.assoc, Scheme.Hom.toImage_imageι]; exact congrArg Scheme.pt.hom e.symm)


  have : IsIso f.imageι := by
    apply f.imageι.isIso_of_localPt
    intro S _ _
    refine ⟨f.imageι.pt_injective, fun y => ?_⟩
    rcases cover E y with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact ⟨f.toImage.pt x, by rw [← Scheme.pt.pt_comp, Scheme.Hom.toImage_imageι]⟩
    · exact ⟨g.pt x, by rw [← Scheme.pt.pt_comp,hg]⟩
  change IsSchemeTheoreticallyDominant f
  rw [← f.toImage_imageι]
  infer_instance


instance : QuasiCompact (Chart.morph E) := QuasiCompact.of_comp _ E.scheme.π
instance : QuasiCompact (High.morph E) := QuasiCompact.of_comp _ E.scheme.π

instance [IsDomain R] : AlgebraicGeometry.IsIntegral E.scheme.X := by
  have hi : IsIrreducible (Set.univ : Set (Sp (Chart.A E))) :=
    (irreducibleSpace_def _).mp inferInstance
  replace hi := (hi.image _ (Chart.morph E).continuous.continuousOn).closure
  rw [Set.image_univ,(Chart.morph E).denseRange.closure_range] at hi
  have := (irreducibleSpace_def _).mpr hi
  exact isIntegral_of_irreducibleSpace_of_isReduced _

lemma mapOn_ext_chart {F : EC R} {f g : E.scheme ⟶ F.scheme}
    (h : mapOn f _ (Chart.point E) = mapOn g _ (Chart.point E)) :
    f = g := by
  apply SFT.Hom.ext
  apply ext_of_dense F.scheme.π (by simp) (Chart.morph E)
  replace h := congrArg (F.lift _) h
  rw [lift_mapOn,lift_mapOn] at h
  exact congrArg Scheme.pt.hom h


/-! ## A local test point at infinity -/

structure Probe where
  D : Type
  [ring : CommRing D]
  [isLocal : IsLocalRing D]
  i : R →+* D
  ε : D →+* R
  [localHom : IsLocalHom ε]
  retract : ε.comp i = RingHom.id R
  P : (E.map i).Pt
  zero : P.map ε = 0
  regular : IsRegular P.z

attribute [instance] Probe.ring Probe.isLocal Probe.localHom

open High in
lemma exists_probe [IsLocalRing R] : Nonempty E.Probe := by
  obtain ⟨j,hj,hz,ht⟩ := exists_map E (RingHom.id R) 0 0 equation_zero
  let p := Ideal.comap j (IsLocalRing.maximalIdeal R)
  let D := Localization.AtPrime p
  let f := algebraMap (A E) D
  let ε : D →+* R := IsLocalization.lift (M := p.primeCompl) (g := j)
    (fun a => not_not.mp a.property)
  have he (a) : ε (f a) = j a := IsLocalization.lift_eq _ _


  have hr : ε.comp (f.comp (inc E)) = RingHom.id R :=
    RingHom.ext fun r => (he _).trans (RingHom.congr_fun hj r)
  have : IsLocalHom ε := .of_surjective _ (fun r => ⟨_, RingHom.congr_fun hr r⟩)
  have hp : ((point E).map f).map ε = 0 := by
    rw [Pt.map_map]
    change (point E).map (ε.comp f) = 0
    rw [show ε.comp f = j from RingHom.ext he, ((atY E).map j).eq_zero,
      (atY E).t_map,(atY E).z_map, pt,pz]
    exact ⟨ht,hz⟩
  have hreg : IsRegular ((point E).map f).z := by
    rw [(atY E).z_map,pz]
    exact isLeftRegular_iff_isRegular.mp (IsSMulRegular.of_flat (S := D)
      (x := z E) (regular_z E).1)
  exact ⟨⟨D,_,_,hr,(point E).map f,hp,hreg⟩⟩

namespace Probe

variable {E} [IsLocalRing R] (a : E.Probe)

lemma notAff : ¬ a.P.IsAff :=
  fun h => Pt.not_isAff_zero (a.zero ▸ h.map a.ε)

lemma atY : a.P.AtY := Pt.atY_of_not a.notAff

omit [IsLocalRing R] in
@[simp] lemma retract_apply (r) : a.ε (a.i r) = r := RingHom.congr_fun a.retract r

@[simp] lemma ε_t : a.ε a.P.t = 0 := by rw [← a.atY.t_map, a.zero, Pt.t_zero]
@[simp] lemma ε_u : a.ε a.P.u = 1 := by rw [← a.atY.u_map, a.zero, Pt.u_zero]


lemma regular_t : IsRegular a.P.t :=
  IsRegular.of_mul_left (b := a.P.t^2) (by
    rw [← pow_succ',a.atY.t_cube]
    exact a.regular.mul (Pt.unit_of_not a.notAff).isRegular)

abbrev L := Localization.Away a.P.z
abbrev j := algebraMap a.D a.L

omit [IsLocalRing R] in
lemma injective : Function.Injective a.j :=
  IsLocalization.injective _ (Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp a.regular))

lemma aff : (a.P.map a.j).IsAff := by
  rw [(a.atY.map _).aff_iff,a.atY.z_map]
  exact IsLocalization.Away.algebraMap_isUnit _

open Chart

lemma exists_generic :
    ∃ g : A E →+* a.L, g.comp (inc E) = a.j.comp a.i ∧
      g (x E) = (a.P.map a.j).x ∧ g (y E) = (a.P.map a.j).y :=
  Chart.exists_map E (a.j.comp a.i) _ _ a.aff.eqn

def g := a.exists_generic.choose

lemma comp : a.g.comp (inc E) = a.j.comp a.i := a.exists_generic.choose_spec.1
lemma gx : a.g (x E) = (a.P.map a.j).x := a.exists_generic.choose_spec.2.1
lemma gy : a.g (y E) = (a.P.map a.j).y := a.exists_generic.choose_spec.2.2


lemma square :
    Sp.map a.g ≫ Chart.morph E = Sp.map a.j ≫ (E.lift _ a.P).hom := by
  suffices (E.lift _ (point E)).map a.g = (E.lift _ a.P).map a.j from
    congrArg Scheme.pt.hom this
  apply E.pt_ext
  · rw [map_lift, map_lift]
    exact (E.π_lift _ _).trans ((congrArg Sp.pt a.comp).trans (E.π_lift _ _).symm)
  · rw [Scheme.pt.pt_map,Scheme.pt.pt_map,emb_lift,emb_lift,← Pt.val_map,← Pt.val_map]
    apply ((Chart.aff E).map a.g).rep.plane.unique
    rw [(Chart.aff E).x_map,(Chart.aff E).y_map,px,py,a.gx,a.gy]
    exact a.aff.rep.plane

end Probe

end OAI.NumberTheory.Transcendence.Modularity.EC
