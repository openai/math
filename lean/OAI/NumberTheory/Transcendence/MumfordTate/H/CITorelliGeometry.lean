module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CITorelliPolynomial
public import OAI.NumberTheory.Transcendence.Geo.Log.HollowDiff
public import OAI.NumberTheory.Transcendence.Geo.Proj.Separates
public import OAI.NumberTheory.Transcendence.Geo.Log.VB

/-!
# Geometric realization of the cone for complete intersections
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry CategoryTheory Function

namespace Hollow

variable {S : Scheme.{0}} (Y : SFT S)

/-! ## Rank -/

lemma omega_vb (m : ℕ) (hs : Smooth Y.π) (hr : ∀ x, Y.π.rdim x = m) :
    (omega Y).VBOfRank m := by
  intro x
  rw [← hr x]
  exact ((LogFam.ofSFT S).obj Y).freeAt_of_strict
    (Filter.Eventually.of_forall (LogSch.unitsMap_strict Y.π)) (Y.π.smoothAt x)

/-! ## Spanning at a stalk by differentials δ s -/

open IsLocalRing in
lemma surj_of_test {R A B : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [Module.Finite R B] (q : A →ₗ[R] B)
    (h : ∀ φ : B →ₛₗ[residue R] ResidueField R, (∀ v, φ (q v) = 0) → ∀ w, φ w = 0) :
    Surjective q := by
  rw [← LinearMap.range_eq_top]
  rcases eq_top_or_exists_le_coatom q.range with h | ⟨m, hm, hq⟩
  · exact h
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp
    (isSimpleModule_iff_isCoatom.mpr hm)
  obtain rfl := eq_maximalIdeal hI
  let f : B →ₗ[R] ResidueField R := e.toLinearMap.comp m.mkQ
  let φ : B →ₛₗ[residue R] ResidueField R :=
    { f with map_smul' := fun a b => (f.map_smul a b).trans (Algebra.smul_def _ _) }
  have hz := h φ fun v => by
    have hv : m.mkQ (q v) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (hq ⟨_, rfl⟩)
    exact (congrArg e hv).trans (map_zero _)
  obtain ⟨b, hb⟩ := (show Surjective φ from e.surjective.comp m.mkQ_surjective) 1
  exact (one_ne_zero (hb.symm.trans (hz _))).elim

lemma dx_base (L : Y.X.Line) (x : Y.X) (b) :
    (cd Y L x).dx (Y.π.mapOs x b) = 0 :=
  Diff.rel_dx (coneBase Y L x) b

variable (L : Y.X.Line)

lemma jet_vanish {ι K : Type} [Field K] (x : Y.X) (a : Y.X.Os x →+* K) [IsLocalHom a]
    (φ : cone Y L x →ₛₗ[a] K)
    (s : ι → Y.X.Raw)
    (hj : Y.π.JetSeparatesAt x s)
    (h : ∀ i, φ (δ Y L x (s i x)) = 0) (w) :
    φ w = 0 := by
  obtain ⟨p, e, rfl⟩ : ∃ (p : Y.X.pt K) (e : p.support = x), a = p.evalOs' x e :=
    ⟨(Y.X.ptOs x).map a,
      by rw [Scheme.pt.support_map, Scheme.pt.support_ptOs], by simp⟩
  subst x
  let v : Y.π.Tangent p := RingHom.Tangent.mk
    (fun b => φ ((cd Y L p.support).dx b))
    (fun b c => by rw [map_add, map_add])
    (fun b c => by rw [Diff.dx_mul, map_add, map_smulₛₗ, map_smulₛₗ]; rfl)
    (fun b => by rw [dx_base, map_zero])
  obtain ⟨hv, hθ⟩ := hj p rfl v (-φ (θ Y L p.support)) fun i => by
    specialize h i
    rw [δ, map_add, map_smulₛₗ, smul_eq_mul] at h
    rw [neg_mul, mul_comm]
    exact eq_neg_of_add_eq_zero_left h
  have hi (m) : φ (inc Y L p.support m) = 0 := by
    induction m using omega_induction with
    | dx b =>
      rw [inc_dx]
      exact congrArg (fun t : Y.π.Tangent p => t b) hv
    | add _ _ ih jh => rw [map_add, map_add, ih, jh, add_zero]
    | smul _ _ ih => rw [map_smul, map_smulₛₗ, ih, smul_zero]
  rw [decomposition Y L _ w, map_add, map_smulₛₗ, hi, neg_eq_zero.mp hθ, smul_zero, add_zero]

/-! ## Polynomial rule -/

open MvPolynomial

variable {R ι : Type} [CommRing R] [Fintype ι] (x : Y.X)
  (g : MvPolynomial ι R →+* Y.X.Os x)
  (hb : ∀ c, (cd Y L x).dx (g (C c)) = 0)

include hb

lemma dx_poly (p : MvPolynomial ι R) :
    (cd Y L x).dx (g p) =
      ∑ i, g (pderiv i p) • (cd Y L x).dx (g (X i)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C => simp [hb]
  | add _ _ ih jh => simp [ih, jh, add_smul, Finset.sum_add_distrib]
  | mul_X p i ih =>
    simp [Diff.dx_mul, ih, pderiv_X, Pi.single_apply, apply_ite g, add_smul, ite_smul,
      mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

lemma sum_δ_poly (p : MvPolynomial ι R) {d} (hp : p.IsHomogeneous d) :
    ∑ i, g (pderiv i p) • δ Y L x (g (X i)) =
      (show cone Y L x from (cd Y L x).dx (g p)) + (g (d • p)) • θ Y L x := by
  rw [dx_poly Y L x g hb p, ← hp.sum_X_mul_pderiv, map_sum, Finset.sum_smul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [δ, smul_add, map_mul, mul_comm, mul_smul]
omit hb in
lemma dx_const {A : Type} [CommRing A] {Y : SchFT A} (L : Y.X.Line)
    (x : Y.X) (c : A) :
    (cd Y L x).dx (Y.π.spCoord c x) = 0 := by
  rw [Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply, dx_base]

end Hollow

namespace MumfordTate.H.CI.Torelli
open ModSh Hollow Limits

variable {P : Format} (f : Eqns P ℂ)

abbrev CForm := cone f.scheme f.O1
abbrev ΩForm := Hollow.omega f.scheme
abbrev coneD (x : f.scheme.X) := δ f.scheme f.O1 x

def coneQ : (A P f.O1).Hom (CForm f) :=
  columns (fun j x => coneD f x (f.coord j x)) (fun j x => by
    unfold twistBy weightA
    rw [zpow_one]
    exact regAt_δ _ _ _ (f.reg_coord j x))

lemma coneQ_unit (x : f.scheme.X) (j : P.J) :
    coneQ f x (unitVec f x j) = coneD f x (f.coord j x) :=
  columns_single ..

lemma omega_vb (hf : f.Good) : (ΩForm f).VBOfRank P.m :=
  Hollow.omega_vb _ _ hf.smooth hf.rdim

lemma cone_vb (hf : f.Good) : (CForm f).VBOfRank (P.m+1) :=
  Hollow.cone_vb _ _ (omega_vb f hf)

lemma coneQ_surj (hf : f.Good) (x : f.scheme.X) :
    Function.Surjective (coneQ f x) := by
  have h : Mono (prod.lift f.scheme.π (f.project ≫ prod.snd)) := by
    rw [← f.project_fst, ← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]
    exact inferInstanceAs (Mono f.ι.hom)
  have hj : f.scheme.π.JetSeparatesAt x f.coord :=
    ((PSpace.hasCoords_relX _).comp f.project).jetSeparatesAt _ _
  have : Module.Finite (f.scheme.X.Os x) (CForm f x) :=
    Module.Finite.of_basis (((cone_vb f hf).exists_basis x).some)
  refine surj_of_test (R := f.scheme.X.Os x) _ fun φ hφ =>
    jet_vanish f.scheme f.O1 x _ φ _ hj (fun i => ?_)
  exact (congrArg φ (coneQ_unit _ _ _)).symm.trans (hφ _)

lemma coneQ_zero (x : f.scheme.X) (i : P.I) :
    coneQ f x (f.jac x i) = 0 := by
  let g := (Pi.evalRingHom f.scheme.X.Os x).comp f.pol
  have hb c : (cd f.scheme f.O1 x).dx (g (MvPolynomial.C c)) = 0 := by
    simp [g, dx_const]
  have h := sum_δ_poly f.scheme f.O1 x g hb (f i) (f.homog i)
  rw [coneQ, columns_apply]
  simpa [g, f.pol_self] using! h

variable [JacSpec] (hf : f.Good)

def coneJac (hf : f.Good) : Jac P f.O1 (CForm f) where
  j := jacMap f
  q := coneQ f
  ses := jacMap_shortExact f hf _ (cone_vb f hf) (coneQ_surj f hf) (coneQ_zero f)
  vb := cone_vb f hf

lemma coneJac_dx (j : P.J) (x : f.scheme.X) :
    (coneJac f hf).dx j x = coneD f x (f.coord j x) :=
  coneQ_unit ..

def coneData (hf : f.Good) (hn : Numerics P) (hc : f.Cohom) :
    Cone P f.O1 (CForm f) (ΩForm f) where
  num := hn
  jac := coneJac f hf
  incl := inc f.scheme f.O1
  eta := η f.scheme f.O1
  ses := ⟨inc_inj f.scheme f.O1, proj_exact f.scheme f.O1, η_surj f.scheme f.O1⟩
  vb := omega_vb f hf
  coord := f.coord
  reg_coord := coord_reg_one f
  eta_dx j x := by rw [coneJac_dx]; exact η_δ ..
  D := Hollow.d f.scheme f.O1
  cartan t x v := cartan (p := 0) f.scheme f.O1 x t v
  anti j t x v := by rw [coneJac_dx]; exact anti f.scheme f.O1 x t _ v
  α := f.scheme.π.spSections
  van := cone_van f hc
  generated := cone_generated f hc

end MumfordTate.H.CI.Torelli
end OAI.NumberTheory.Transcendence
