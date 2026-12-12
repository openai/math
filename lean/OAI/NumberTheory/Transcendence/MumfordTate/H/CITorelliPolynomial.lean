module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CITorelliCone
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgTangent
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgJacSpec

/-!
# Applying the abstract recurrence to CI equations: polynomial aspects

The geometric construction (especially cone, dx, exact sequences and
Hodge lift compatibility) is separate. Here we relate cone conditions
and conclusions to calculations with the polynomials, in particular
Lie scalar and tangent.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Torelli

open ModSh Function

/-! ## Helpers for maps out of a sum of line bundles -/
section
variable {X : Type} [TopologicalSpace X] {R : RingSh.{_,0} (TopSite X)}
  {ι : Type} [Fintype ι] {L : LineBundle R} {d : ι → ℤ} {M : ShM R}

def columns (v : ι → M.Raw) (h : ∀ i x, (M.twistBy L (d i)).RegAt x (v i)) :
    (L.negSum d).Hom M :=
  Hom.lsum (M := fun i ↦ L.powMod (-d i)) (fun i ↦ homOfLine (v i) (by
    rw [zpow_neg,inv_inv]
    exact fun x _ ↦ h i x))

lemma columns_apply (v : ι → M.Raw) (h : ∀ i x, (M.twistBy L (d i)).RegAt x (v i))
    (x : X) (a : ι → R x) :
    columns v h x a = ∑ i, a i • v i x := by
  rw [columns, Hom.lsum_apply]
  rfl

variable [DecidableEq ι]

lemma columns_single (v : ι → M.Raw) (h : ∀ i x, (M.twistBy L (d i)).RegAt x (v i))
    (x : X) (i : ι) :
    columns v h x (show ι → R x from Pi.single i 1) = v i x := by
  rw [columns_apply]
  simp [Pi.single_apply, ite_smul]

lemma columns_ext {g g' : (L.negSum d).Hom M}
    (h : ∀ (x : X) (i : ι), g x (show ι → R x from Pi.single i 1) =
      g' x (show ι → R x from Pi.single i 1)) : g = g' :=
  Hom.ext (funext fun x ↦ (Pi.basisFun (R x) ι).ext (fun i ↦ by rw [Pi.basisFun_apply]; exact h x i))

lemma column_reg (g : (L.negSum d).Hom R.self) (i : ι) :
    (L ^ d i).Reg (fun x ↦ g x (show ι → R x from Pi.single i 1)) := by
  have := reg_powCoeff L (-d i) 0 (g.comp (single (fun i ↦ L.powMod (-d i)) i))
  rwa [zero_sub, neg_neg] at this

def rowMap (e : ℤ) (v : ι → R.Raw) (h : ∀ i, (L ^ (d i + e)).Reg (v i)) :
    (L.negSum d).Hom (L.powMod e) :=
  columns v (fun i x ↦ by
    change ((L ^ d i) * (L ^ e)).RegAt x (v i)
    rw [← zpow_add]
    exact h i x)

omit [DecidableEq ι] in
lemma rowMap_apply (e : ℤ) (v : ι → R.Raw) (h : ∀ i, (L ^ (d i + e)).Reg (v i))
    (x : X) (a : ι → R x) :
    rowMap e v h x a = ∑ i, a i * v i x :=
  columns_apply (M := L.powMod e) _ _ _ _

end

open MvPolynomial

variable {P : Format} (f : Eqns P ℂ)

/-- The bundle-map Jacobian. -/
def jacMap : (N P f.O1).Hom (A P f.O1) :=
  Hom.pi (fun j ↦ rowMap (-1) (fun i ↦ f.pol (pderiv j (f i))) (fun i ↦ by
    rw [show weightN P i + -1 = ((P.d i - 1 : ℕ) : ℤ) by
      have := P.two_le i; unfold weightN; omega, zpow_natCast]
    exact f.reg_pol ((f.homog i).pderiv)))

def changeMap (δ : Eqns P ℂ) :
    (N P f.O1).Hom f.scheme.X.𝒪.self :=
  rowMap 0 (fun i ↦ f.pol (δ i)) (fun i ↦ by
    rw [add_zero, weightN, zpow_natCast]
    exact f.reg_pol (δ.homog i))

def ambientMap (B : Matrix P.J P.J ℂ) :
    (A P f.O1).Hom f.scheme.X.𝒪.self :=
  rowMap 0 (fun j ↦ f.pol (mulX B j)) (fun j ↦ by
    rw [add_zero, weightA, zpow_one]
    simpa using f.reg_pol (homog_mulX B j))

variable {ι : Type}

abbrev unitVec [DecidableEq ι] (x : f.scheme.X) (i : ι) : ι → f.scheme.X.Os x :=
  Pi.single i 1

lemma jacMap_apply (x : f.scheme.X) (a : P.I → f.scheme.X.Os x) (j : P.J) :
    jacMap f x a j = ∑ i, a i * f.jac x i j :=
  rowMap_apply (d := weightN P) (L := f.O1) (-1) (fun i ↦ f.pol (pderiv j (f i))) _ _ _

lemma jacMap_unit (x : f.scheme.X) (i : P.I) :
    jacMap f x (unitVec f x i) = f.jac x i := by
  funext j
  rw [jacMap_apply]
  simp [unitVec,Pi.single_apply]

lemma changeMap_unit (δ : Eqns P ℂ) (x : f.scheme.X) (i : P.I) :
    changeMap f δ x (unitVec f x i) = f.pol (δ i) x := by
  rw [changeMap, rowMap_apply]
  simp [unitVec,Pi.single_apply]

lemma ambientMap_unit (B : Matrix P.J P.J ℂ) (x : f.scheme.X) (j : P.J) :
    ambientMap f B x (unitVec f x j) = f.pol (mulX B j) x := by
  rw [ambientMap, rowMap_apply]
  simp [unitVec,Pi.single_apply]

lemma jacAct_changeMap (B : Matrix P.J P.J ℂ) :
    (ambientMap f B).comp (jacMap f) = changeMap f (f.jacAct B) := by
  apply columns_ext
  intro x i
  rw [Hom.comp_stalk, LinearMap.comp_apply, jacMap_unit, changeMap_unit,
    ambientMap, rowMap_apply, Eqns.jacAct_apply, map_sum]
  simp only [map_mul, Finset.sum_apply, Pi.mul_apply]
  rfl

lemma degreeOne_zero {p : MvPolynomial P.J ℂ} (hp : p.IsHomogeneous 1)
    (h : p ∈ f.ideal) : p = 0 := by
  obtain ⟨q,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  rw [← homogeneousComponent_eq_self hp,map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← sum_homogeneousComponent (q i), Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous k (q i)).mul (f.homog i))]
  exact ite_eq_right (by have := P.two_le i; omega)

lemma ambientMap_injective (hf : f.Cohom) : Injective (ambientMap f) := by
  intro B B' h
  ext i j
  have h1 : mulX B i = mulX B' i := by
    have hp := (homog_mulX B i).sub (homog_mulX B' i)
    refine sub_eq_zero.mp (degreeOne_zero f hp (hf.kernel hp ?_))
    rw [map_sub, sub_eq_zero]
    funext x
    rw [← ambientMap_unit, ← ambientMap_unit,h]
  simpa [mulX_apply,Pi.single_apply] using
    congrArg (eval (Pi.single j (1:ℂ))) h1

lemma ambientMap_surjective (hf : f.Cohom) : Surjective (ambientMap f) := by
  intro g
  choose p hp e using fun j ↦ hf.sections 1
    (s := fun x ↦ g x (unitVec f x j))
    (by simpa [weightA] using column_reg g j)
  choose b hb using fun j ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    ((homogeneousSubmodule_one_eq_span_X (σ := P.J) (R := ℂ)) ▸
      (mem_homogeneousSubmodule _ _ |>.mpr (hp j)))
  refine ⟨Matrix.of b, columns_ext fun x j ↦ ?_⟩
  rw [ambientMap_unit, mulX_apply]
  simp only [Matrix.of_apply,C_mul',hb,e]

lemma coord_reg_one (j : P.J) :
    (f.O1 ^ (1:ℤ)).Reg (f.coord j) := by simpa using f.reg_coord j

lemma cone_van (hf : f.Cohom) {t n : ℤ}
    (hn : 0 < n) (ht : n = P.m → P.canDeg < t) :
    Subsingleton ((f.O1.powMod t).H n) := by
  by_cases h : n = P.m
  · subst n; exact hf.vanish_top (ht rfl)
  exact hf.vanish t hn.ne' h

lemma cone_generated (hf : f.Cohom) (t u : ℤ) (e : t+1 = u) (hu : 0 < u)
    (x : (f.O1.powMod u).H 0) :
    ∃ y : P.J → (f.O1.powMod t).H 0,
      x = ∑ j, (lineMul f.O1 (coord_reg_one f j) t u e).H 0 (y j) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n:ℤ) = t := ⟨t.toNat,by omega⟩
  obtain rfl : u = ((n+1:ℕ):ℤ) := by omega
  obtain ⟨s,rfl⟩ := (f.O1.powMod _).hZero.surjective x
  obtain ⟨p,hp,h⟩ := hf.sections (n+1) (s := fun x ↦ s x ())
    (by rw [← zpow_natCast]; exact LineBundle.reg_sections _ s)
  let q j := (((n+1:ℕ):ℂ)⁻¹) • pderiv j p
  have hq j : (q j).IsHomogeneous n :=
    (homogeneousSubmodule P.J ℂ n).smul_mem _ hp.pderiv
  have eq : ∑ j, X j * q j = p := by
    simp only [q,mul_smul_comm,← Finset.smul_sum,hp.sum_X_mul_pderiv]
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
  refine ⟨fun j ↦ (f.O1.powMod n).hZero (f.sectionMap n ⟨q j,hq j⟩), ?_⟩
  simp_rw [Hom.H_hZero, ← map_sum]
  congr 1
  ext x
  have hval := congrFun h x
  rw [← eq,map_sum,Finset.sum_apply] at hval
  simp_rw [map_mul,Eqns.pol_X, Pi.mul_apply] at hval
  refine hval.symm.trans ?_
  rw [← ModSh.eval_apply (f.O1.powMod _), map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ModSh.eval_apply, Hom.sections_apply,lineMul_apply]
  rfl

lemma constant_of_self (hf : f.Cohom)
    (g : f.scheme.X.𝒪.self.Hom f.scheme.X.𝒪.self) :
    ∃ a : ℂ, ∀ x (b : f.scheme.X.Os x), g x b = f.pol (C a) x * b := by
  obtain ⟨p,hp,h⟩ := hf.sections 0 (s := fun x ↦ g x (1 : f.scheme.X.Os x)) (by
    simpa using reg_powCoeff f.O1 0 0 g)
  rw [← homogeneousComponent_eq_self hp, homogeneousComponent_zero] at h
  refine ⟨p.coeff 0, fun x (b : f.scheme.X.Os x) ↦ ?_⟩
  rw [h,mul_comm]
  let gx : f.scheme.X.Os x →ₗ[f.scheme.X.Os x] f.scheme.X.Os x := g x
  have e := gx.map_smul b (1 : f.scheme.X.Os x)
  change gx (b * 1) = b * gx 1 at e
  simpa only [mul_one] using e

variable {C₀ Ω : ShM f.scheme.X.𝒪}

theorem lieScalar_of_cone (hf : f.Cohom) (c : Cone P f.O1 C₀ Ω)
    (hα : c.α = f.scheme.π.spSections) (hx : c.coord = f.coord)
    (hj : c.jac.j = jacMap f) : f.LieScalar := by
  intro B hB
  have hz : (ambientMap f B).comp c.jac.j = 0 := by
    rw [hj,jacAct_changeMap]
    apply columns_ext
    intro x i
    rw [changeMap_unit, show f.pol (f.jacAct B i) = 0 from f.ideal_le_ker (hB i)]
    rfl
  obtain ⟨g,hg⟩ := c.rigidity (by rw [hα]; exact hf.duality) _ hz
  obtain ⟨a,ha⟩ := constant_of_self f hf g
  refine ⟨a, ambientMap_injective f hf ?_⟩
  rw [← hg]
  apply columns_ext
  intro x j
  rw [ambientMap_unit, mulX_smul, mulX_one, Pi.smul_apply, smul_eq_C_mul, map_mul, Eqns.pol_X]
  change g x (c.eta x (c.jac.dx j x)) = _
  rw [ha,c.eta_dx,hx]
  rfl

theorem tangent_of_cone (hf : f.Cohom) (c : Cone P f.O1 C₀ Ω)
    (hα : c.α = f.scheme.π.spSections)
    (hj : c.jac.j = jacMap f) (δ : Eqns P ℂ)
    {E : ShM f.scheme.X.𝒪} {i : f.scheme.X.𝒪.self.Hom E}
    {p : E.Hom C₀} (hs : ShortExact i p) (hl : c.Lifts p)
    (v : (A P f.O1).Hom E)
    (hu : i.comp (changeMap f δ) = v.comp (jacMap f))
    (hv : p.comp v = c.jac.q) :
    f.Tangent δ := by
  obtain ⟨z,hz⟩ := c.detect (by rw [hα]; exact hf.duality) hs hl
    (changeMap f δ) v (by rwa [hj]) hv
  obtain ⟨B,rfl⟩ := ambientMap_surjective f hf z
  rw [hj,jacAct_changeMap] at hz
  refine ⟨B, fun k ↦ hf.kernel ((δ.homog k).sub ((f.jacAct B).homog k)) ?_⟩
  rw [map_sub,sub_eq_zero]
  funext x
  rw [← changeMap_unit, ← changeMap_unit,hz]

/-! ## Jacobian exactness helper -/

lemma exact_of_split_rank {R U V W : Type} [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Module.Finite R V]
    (e : (U × W) ≃ₗ[R] V) (i : U →ₗ[R] V) (r : V →ₗ[R] U)
    (h : LeftInverse r i) (q : V →ₗ[R] W)
    (hq : Surjective q) (hz : ∀ a, q (i a) = 0) :
    Exact i q := by
  have hsur : Surjective (r.prod q) := by
    rintro ⟨u,w⟩
    obtain ⟨v,rfl⟩ := hq w
    refine ⟨v + i (u - r v), Prod.ext ?_ ?_⟩
    · change r _ = _
      rw [map_add,h,add_sub_cancel]
    · change q _ = _
      rw [map_add,hz,add_zero]
  have hi : Injective (r.prod q) := fun _ _ h ↦
    (OrzechProperty.injective_of_surjective_endomorphism (e.toLinearMap.comp (r.prod q))
      (e.surjective.comp hsur)) (congrArg e h)
  intro v
  constructor
  · exact fun hv ↦ ⟨r v, hi (Prod.ext (h _) ((hz _).trans hv.symm))⟩
  · rintro ⟨u,rfl⟩; exact hz u

lemma jacMap_left [JacSpec] (hf : f.Good) (x : f.scheme.X) :
    ∃ r : (P.J → f.scheme.X.Os x) →ₗ[f.scheme.X.Os x] (P.I → f.scheme.X.Os x),
      LeftInverse r (jacMap f x) := by
  obtain ⟨B,hB⟩ := JacSpec.right_inv hf x
  refine ⟨B.vecMulLinear, fun a ↦ ?_⟩
  rw [show jacMap f x a = Matrix.vecMul a (f.jac x) from funext (jacMap_apply f x a),
    Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul,hB,Matrix.vecMul_one]

lemma jacMap_shortExact [JacSpec] (hf : f.Good)
    (q : (A P f.O1).Hom C₀) (hr : C₀.VBOfRank (P.m+1))
    (hs : ∀ x, Surjective (q x))
    (hz : ∀ x i, q x (f.jac x i) = 0) : ShortExact (jacMap f) q where
  surj := hs
  inj x := by
    obtain ⟨_,h⟩ := jacMap_left f hf x
    exact h.injective
  exact x := by
    obtain ⟨r,h⟩ := jacMap_left f hf x
    obtain ⟨b⟩ := hr.exists_basis x
    let e := ((Pi.basisFun (f.scheme.X.Os x) P.I).prod b).equiv (Pi.basisFun _ P.J)
      (Fintype.equivOfCardEq (by simp [Format.I,Format.J,Format.M]; omega))
    apply exact_of_split_rank e _ r h _ (hs x)
    have : q.comp (jacMap f) = 0 := columns_ext fun y i ↦ by
      rw [Hom.comp_stalk,LinearMap.comp_apply,jacMap_unit,hz]; rfl
    intro a
    exact congrArg (fun g => Hom.stalk g x a) this

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Torelli
