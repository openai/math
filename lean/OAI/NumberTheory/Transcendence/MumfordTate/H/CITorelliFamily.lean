module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CITorelliGeometry
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CITorelliSpec
public import OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial

/-!
# The line family and conclusions

We apply the cone arguments to the actual line families and prove
`LieRigidity` and `LineDetector`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Torelli

open AlgebraicGeometry CategoryTheory Function ModSh Hollow

/-! ## Form lifting -/

section
variable {S : Scheme.{0}} {X Y : SFT S} {L : X.X.Line} {J : Y.X.Line}
  (i : X ⟶ Y) (h : i.hom.lineMap J = L)

abbrev restriction : (i.hom.map𝒪.pullMod (cone Y J)).Hom (cone X L) :=
  (coneMap i h).fromPull

lemma restriction_unit (x : X.X) (w) :
    restriction i h x (i.hom.map𝒪.unitMod (cone Y J) x w) =
      coneMap i h x w :=
  ModSh.Map.fromPull_unitMod ..

abbrev exteriorBasis (Y : SFT S) (p : ℕ) :
    ((Hollow.omega Y).exterior p).Equiv (IVHS.forms Y p) :=
  (ord Y).exteriorPiece p

abbrev liftMap (J : Y.X.Line) :=
  (i.hom.map𝒪.unitMod (cone Y J)).precomp (inc Y J)

def liftForms (J : Y.X.Line) (p : ℕ) :
    (i.hom.map𝒪.pullMod (IVHS.forms Y p)).Hom
      ((i.hom.map𝒪.pullMod (cone Y J)).exterior p) :=
  (((liftMap i J).exterior p).precomp (exteriorBasis Y p).symm.toHom).fromPull

lemma lift_natural (p : ℕ) :
    ((liftMap i J).exterior p).postcomp ((restriction i h).exterior p) =
      ((omegaMap i).exterior p).postcomp ((inc X L).exterior p) := by
  refine ModSh.Map.exterior_ext ?_
  intro x v
  rw [ModSh.Map.postcomp_stalk, ModSh.Map.postcomp_stalk,
    LinearMap.comp_apply, LinearMap.comp_apply,
    ModSh.Map.exterior_wedge, ModSh.Map.exterior_wedge,
    Hom.exterior_wedge, Hom.exterior_wedge]
  congr 1
  ext j
  change restriction i h x (i.hom.map𝒪.unitMod (cone Y J) x (inc Y J _ (v j))) =
    inc X L x (omegaMap i x (v j))
  rw [restriction_unit, coneMap_inc]

lemma exteriorBasis_natural (p : ℕ) :
    (IVHS.formsMap i p).precomp (exteriorBasis Y p).toHom =
      ((omegaMap i).exterior p).postcomp (exteriorBasis X p).toHom :=
  (LogFam.Map.allows ((LogFam.ofSFT S).map i)).naturality_exteriorPiece _

lemma lift_square (p : ℕ) :
    ((restriction i h).exterior p).comp (liftForms i J p) =
      ((inc X L).exterior p).comp
        ((exteriorBasis X p).symm.toHom.comp (IVHS.restrict i p)) := by
  apply (i.hom.map𝒪.isBC_unitMod _).ext_hom
  intro x w
  rw [Hom.comp_stalk, Hom.comp_stalk, Hom.comp_stalk, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, liftForms, IVHS.restrict,
    ModSh.Map.fromPull_unitMod, ModSh.Map.fromPull_unitMod]
  obtain ⟨v, rfl⟩ := (exteriorBasis Y p (i.hom x)).surjective w
  have nat : IVHS.formsMap i p x (exteriorBasis Y p _ v) =
      exteriorBasis X p x ((omegaMap i).exterior p x v) :=
    congrArg (fun f => ModSh.Map.stalk f x v) (exteriorBasis_natural i p)
  change (restriction i h).exterior p x
      ((liftMap i J).exterior p x
        ((exteriorBasis Y p _).symm (exteriorBasis Y p _ v))) =
    (inc X L).exterior p x
      ((exteriorBasis X p x).symm (IVHS.formsMap i p x (exteriorBasis Y p _ v)))
  rw [nat, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact congrArg (fun f => ModSh.Map.stalk f x v) (lift_natural i h p)

lemma lift_class {m : ℤ} (hl : IVHS.LiftsForms m i) (p : ℕ) (n : ℤ) (e : n = m - p)
    (x : ((Hollow.omega X).exterior p).H n) :
    ∃ y, ((restriction i h).exterior p).H n y = ((inc X L).exterior p).H n x := by
  have hs : Surjective ((IVHS.restrict i p).H n) := by subst n; exact hl p
  obtain ⟨z, hz⟩ := hs ((exteriorBasis X p).toHom.H n x)
  refine ⟨(liftForms i J p).H n z, ?_⟩
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, lift_square, Hom.comp_H, Hom.comp_H,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hz, ← AddMonoidHom.comp_apply
      (f := (exteriorBasis X p).toHom.H n), ← Hom.comp_H]
  have he : (exteriorBasis X p).symm.toHom.comp (exteriorBasis X p).toHom = Hom.id _ :=
    Hom.ext (funext fun y => LinearMap.ext (fun _ => LinearEquiv.symm_apply_apply ..))
  rw [he, Hom.id_H]; rfl

end

/-! ## Chart bases -/

open Module

lemma chart_basis {S : Scheme.{0}} (Y : SFT S) (L : Y.X.Line)
    (x : Y.X) {ι : Type} (z : ι → Y.X.Os x) (hz : Y.π.Chart x z) :
    ∃ b : Basis (ι ⊕ Unit) (Y.X.Os x) (cone Y L x),
      ∀ i, b (.inl i) = (cd Y L x).dx (z i) := by
  let e : cone Y L x ≃ₗ[Y.X.𝒪 x] Hollow.omega Y x × Y.X.𝒪 x :=
    { split Y L x with
      invFun := fun p => inc Y L x p.1 + p.2 • θ Y L x
      left_inv := fun v => (decomposition Y L x v).symm
      right_inv := fun (v, a) => by
        change split Y L x (inc Y L x v + a • θ Y L x) = _
        rw [map_add, map_smul, split_inc, split_θ]
        ext <;> simp }
  obtain ⟨b, hb⟩ : ∃ b : Basis ι (Y.X.𝒪 x) (Hollow.omega Y x),
      ∀ i, b i = (od Y x).dx (z i) :=
    ⟨_, ((LogFam.ofSFT S).obj Y).strictBasis_apply (LogSch.unitsMap_strict Y.π x) hz⟩
  refine ⟨((b.prod (Basis.singleton Unit _)).map e.symm), fun i => ?_⟩
  apply e.injective
  rw [Basis.map_apply, e.apply_symm_apply]
  change _ = split Y L x _
  rw [split_dx]
  simp [hb]

variable (B : IVHS.Param)

-- As in One/H/IVHS/LineData.
lemma chart_t (x : Sp B.R) :
    B.abs.Chart x (fun _ : Unit => Sp.raw B.t x) := by
  apply Sp.chart_map (z := fun _ : Unit => B.t)
  · exact (Sp.fp_map_iff _).mp (inferInstanceAs (LocallyOfFinitePresentation B.abs))
  rw [IsScalarTower.algebraMap_eq ℂ (Polynomial ℂ) B.R]
  have he : (algebraMap (Polynomial ℂ) B.R).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr
      (Algebra.FormallyEtale.of_isLocalization (Submonoid.powers B.D))
  exact he.formalChart_polynomial Polynomial.X (by simp)

abbrev indices (m : ℕ) := (Unit ⊕ Fin m) ⊕ Unit
abbrev first {m : ℕ} : indices m := .inl (.inl ())

lemma dt_basis (Y : SchFT B.R) (L : Y.X.Line) (x : Y.X)
    (hs : Smooth Y.π) (m : ℕ) (hr : Y.π.rdim x = m) :
    ∃ b : Basis (indices m) (Y.X.Os x) (cone (Y.post B.abs) L x),
      b first = (cd (Y.post B.abs) L x).dx (Y.π.spCoord B.t x) := by
  subst m
  obtain ⟨z, hz⟩ := (Y.π.smoothAt x).exists_chart
  obtain ⟨b, hb⟩ := chart_basis (Y.post B.abs) L x _ (hz.comp (chart_t B _))
  exact ⟨b, hb (.inl ())⟩

/-! ## Family of a line -/

variable {P : Format} (f g : Eqns P ℂ)

local notation "X₀" => f.scheme
local notation "F₁" => f.line g B
local notation "Y₁" => Eqns.scheme F₁
local notation "Y₂" => SFT.post Y₁ B.abs
local notation "C₁" => cone Y₂ (Eqns.O1 F₁)
local notation "d₁" => cd Y₂ (Eqns.O1 F₁)
local notation "δ₁" => δ Y₂ (Eqns.O1 F₁)

abbrev cart := (F₁).cart (B.ev 0 B.good_zero) (f.line_zero g B)
abbrev incl := IVHS.Param.incl (cart B f g)

local notation "ι₁" => incl B f g

lemma line_eq : (ι₁).hom.lineMap (F₁).O1 = f.O1 :=
  (F₁).cart_O1 _ (f.line_zero g B)

abbrev familyE : ShM (X₀).X.𝒪 := (ι₁).hom.map𝒪.pullMod C₁
abbrev familyU := (ι₁).hom.map𝒪.unitMod C₁
abbrev familyP : (familyE B f g).Hom (CForm f) :=
  restriction ι₁ (line_eq B f g)

abbrev tSection := (Y₁).π.spCoord B.t
abbrev pull := (ι₁).hom

local notation "T₁" => tSection B f g
local notation "π₁" => pull B f g
local notation "E₁" => familyE B f g
local notation "U₁" => familyU B f g
local notation "p₁" => familyP B f g

def dt (x : (X₀).X) : E₁ x :=
  U₁ x ((d₁ (π₁ x)).dx (T₁ (π₁ x)))

def familyI : (X₀).X.𝒪.self.Hom E₁ where
  stalk x := LinearMap.toSpanSingleton ((X₀).X.𝒪 x) _ (-dt B f g x)
  good := Sheets.map_of_regAt (by
    intro x a ha
    have hd : (E₁).RegAt x (dt B f g) :=
      (U₁).regAt ((diff Y₂ (F₁).O1).map_dx.regAt
        (((Y₁).X.regAt_𝒪).mpr ((Y₁).π.regAt_spCoord B.t _)))
    exact (show (X₀).X.𝒪.RegAt x a from ha).smul hd.neg)

lemma familyI_apply (x : (X₀).X) (a : (X₀).X.𝒪 x) :
    familyI B f g x a = a • (-dt B f g x) := rfl

def familyV : (A P f.O1).Hom E₁ :=
  columns
    (fun j => (U₁).rawMap (fun y => δ₁ y ((F₁).coord j y)))
    (fun j x => by
      unfold twistBy weightA
      rw [zpow_one, ← line_eq B f g]
      exact ((U₁).twist (F₁).O1).regAt
        (regAt_δ Y₂ _ _ ((F₁).reg_coord j _)))

lemma familyP_unit (x : (X₀).X) (w) :
    p₁ x (U₁ x w) = coneMap ι₁ (line_eq B f g) x w :=
  restriction_unit ..

lemma pull_t (x : (X₀).X) :
    (π₁).map𝒪 x (T₁ (π₁ x)) = 0 := by
  change (cart B f g).hom.rawMap ((Y₁).π.spCoord B.t) x = _
  rw [← Scheme.Hom.comp_spCoord, (cart B f g).over,
    Scheme.Hom.spCoord_comp_map, B.ev_t, map_zero]
  rfl

lemma familyP_dt (x : (X₀).X) : p₁ x (dt B f g x) = 0 := by
  rw [dt, familyP_unit, coneMap_dx, pull_t, map_zero]

lemma familyP_V : (p₁).comp (familyV B f g) = coneQ f := by
  apply columns_ext
  intro x j
  rw [coneQ_unit, Hom.comp_stalk, LinearMap.comp_apply, familyV, columns_single]
  rw [ModSh.Map.rawMap_apply, familyP_unit, coneMap_δ]
  exact congrArg (coneD f x)
    (congrFun ((F₁).cart_coord _ (f.line_zero g B) j) x)

lemma pull_basis (hg : (F₁).Good) (x : (X₀).X) :
    ∃ b : Basis (indices P.m) ((X₀).X.𝒪 x) (E₁ x),
      b first = dt B f g x := by
  obtain ⟨b, hb⟩ := dt_basis B Y₁ (F₁).O1 (π₁ x) hg.smooth P.m (hg.rdim _)
  have h := (ι₁).hom.map𝒪.isBC_unitMod C₁ x
  exact ⟨h.basis b, (h.basis_apply b first).trans (congrArg (U₁ x) hb)⟩

lemma exact_line {R V W : Type} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (n : ℕ)
    (b : Basis (indices n) R V) (c : Basis (Fin (n+1)) R W)
    (i : R →ₗ[R] V) (p : V →ₗ[R] W)
    (hi : ∀ a, i a = a • (-b first)) (hp : Surjective p)
    (hz : p (b first) = 0) :
    Injective i ∧ Exact i p := by
  have h : LeftInverse (-(b.coord first)) i := fun a => by
    rw [LinearMap.neg_apply, hi, map_smul, map_neg]
    simp
  let e := ((Basis.singleton Unit R).prod c).equiv b
    (Fintype.equivOfCardEq (by simp [indices]; omega))
  have := Module.Finite.of_basis b
  exact ⟨h.injective, exact_of_split_rank e _ _ h _ hp
    (fun a => by rw [hi, map_smul, map_neg, hz, neg_zero, smul_zero])⟩

lemma family_ses (hf : f.Good) (hg : (F₁).Good) :
    ShortExact (familyI B f g) p₁ := by
  have hp (x : (X₀).X) : Surjective (p₁ x) := by
    intro w
    obtain ⟨a, rfl⟩ := coneQ_surj f hf x w
    rw [← familyP_V B f g]
    exact ⟨familyV B f g x a, rfl⟩
  have h (x : (X₀).X) :=
    (pull_basis B f g hg x).elim fun b hb =>
      exact_line P.m b ((cone_vb f hf).exists_basis x).some
        (familyI B f g x) _ (fun _ => by rw [hb]; rfl) (hp x)
        (hb.symm ▸ familyP_dt B f g x)
  exact ⟨fun x => (h x).1, fun x => (h x).2, hp⟩

abbrev linePol :=
  (F₁).pol.comp (MvPolynomial.map (algebraMap ℂ B.R))

local notation "P₁" => linePol B f g

lemma line_pol (i : P.I) : P₁ (f i) = -(T₁ * P₁ (g i)) := by
  have h := (F₁).pol_self i
  change (F₁).pol (MvPolynomial.map _ (f i) + B.t • MvPolynomial.map _ (g i)) = 0 at h
  rw [MvPolynomial.smul_eq_C_mul, map_add, map_mul, Eqns.pol_C] at h
  exact eq_neg_of_add_eq_zero_left h

lemma pull_pol (x : (X₀).X) (q : MvPolynomial P.J ℂ) :
    (π₁).map𝒪 x (P₁ q (π₁ x)) = f.pol q x := by
  have h := (F₁).cart_pol _ (f.line_zero g B)
    (MvPolynomial.map (algebraMap ℂ B.R) q)
  rw [MvPolynomial.map_map,
    show (B.ev 0 B.good_zero).comp (algebraMap ℂ B.R) = RingHom.id ℂ from
      RingHom.ext (B.ev_const 0 B.good_zero), MvPolynomial.map_id] at h
  exact congrFun h x

lemma pol_X (j : P.J) :
    P₁ (MvPolynomial.X j) = (F₁).coord j := by simp [linePol]

lemma dx_C (y : (Y₁).X) (c : ℂ) :
    (d₁ y).dx (P₁ (MvPolynomial.C c) y) = 0 := by
  rw [linePol, RingHom.comp_apply, MvPolynomial.map_C, Eqns.pol_C,
    ← Scheme.Hom.spCoord_comp_map]
  exact dx_const (Y := Y₂) (F₁).O1 y c

lemma line_dx (x : (X₀).X) (i : P.I) :
    U₁ x ((d₁ (π₁ x)).dx (P₁ (f i) (π₁ x))) =
      familyI B f g x (f.pol (g i) x) := by
  rw [line_pol, Pi.neg_apply, Pi.mul_apply, map_neg, map_neg,
    Diff.dx_mul, map_add, map_smulₛₗ, map_smulₛₗ,
    pull_t, pull_pol, zero_smul, zero_add, familyI_apply, smul_neg]
  rfl

lemma family_relation :
    (familyI B f g).comp (changeMap f g) = (familyV B f g).comp (jacMap f) := by
  apply columns_ext
  intro x i
  have h := sum_δ_poly Y₂ (F₁).O1 (π₁ x)
    ((Pi.evalRingHom _ (π₁ x)).comp P₁) (dx_C B f g (π₁ x)) (f i) (f.homog i)
  simp only [RingHom.comp_apply _ P₁, Pi.evalRingHom_apply, pol_X] at h
  replace h := congrArg (U₁ x) h
  rw [map_sum, map_add, line_dx, map_smulₛₗ, pull_pol, map_nsmul,
    Eqns.pol_self, smul_zero, Pi.zero_apply, zero_smul, add_zero] at h
  rw [Hom.comp_stalk, Hom.comp_stalk, LinearMap.comp_apply, LinearMap.comp_apply,
    jacMap_unit, changeMap_unit, familyV, columns_apply]
  refine h.symm.trans (Finset.sum_congr rfl (fun j _ => ?_))
  rw [map_smulₛₗ, pull_pol]
  rfl

theorem family_tangent [JacSpec] (hn : Numerics P)
    (hf : f.Good) (hc : f.Cohom) (hg : (F₁).Good)
    (hl : IVHS.LiftsForms P.m ι₁) :
    f.Tangent g := by
  let c := coneData f hf hn hc
  have h : c.Lifts p₁ :=
    lift_class ι₁ (line_eq B f g) hl
  exact tangent_of_cone f hc c rfl rfl g
    (family_ses B f g hf hg) h (familyV B f g)
    (family_relation B f g) (familyP_V B f g)

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Torelli

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI

open Torelli

theorem LieRigidity.assemblyStep [JacSpec] [CICohom] : LieRigidity where
  lieScalar {P} hm hr hP {f} hf := by
    have hc := CICohom.cohom hm hf
    exact lieScalar_of_cone f hc
      (coneData f hf (numerics P hm hr hP) hc) rfl rfl rfl

theorem LineDetector.assemblyStep [JacSpec] [CICohom] : LineDetector where
  tangent {P} hm hr hP {f δ} hf {B} hg hl :=
    family_tangent B f δ (numerics P hm hr hP) hf (CICohom.cohom hm hf) hg hl

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
