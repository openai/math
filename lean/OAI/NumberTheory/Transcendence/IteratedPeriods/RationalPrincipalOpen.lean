module

public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Rational principal opens

The nonvanishing locus of a rational multivariate polynomial is the space of
complex points of the corresponding localization. Coordinates also describe
generic points, refinement maps and the topology of the nonvanishing locus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

/-- A nonempty rational principal open. -/
structure RationalPrincipalOpen (ι : Type) where
  poly : MvPolynomial ι ℚ
  ne_zero : poly ≠ 0

namespace RationalPrincipalOpen

open AlgebraicGeometry

variable {ι : Type} (c : RationalPrincipalOpen ι)
local notation "P" => MvPolynomial ι ℚ

abbrev R : Type := Localization.Away c.poly

def domain : Set (ι → ℂ) := {x | MvPolynomial.aeval x c.poly ≠ 0}

lemma mem_domain {x} : x ∈ c.domain ↔ MvPolynomial.aeval x c.poly ≠ 0 := .rfl

private lemma continuous_aeval (p : P) :
    Continuous (fun x : ι → ℂ => MvPolynomial.aeval x p) := by
  simpa only [MvPolynomial.eval_map, MvPolynomial.aeval_def] using
    MvPolynomial.continuous_eval (p.map (algebraMap ℚ ℂ))

lemma isOpen_domain : IsOpen c.domain :=
  isOpen_ne_fun (continuous_aeval _) continuous_const

def coordinate (i : ι) := algebraMap P c.R (MvPolynomial.X i)

lemma hom_ext {A : Type} [CommRing A] (u v : c.R →+* A)
    (h : ∀ i, u (c.coordinate i) = v (c.coordinate i)) : u = v := by
  apply IsLocalization.ringHom_ext (Submonoid.powers c.poly)
  ext : 1
  · exact Subsingleton.elim ..
  · exact h _

def evaluate (x : c.domain) : c.R →+* ℂ :=
  IsLocalization.Away.lift c.poly (g := (MvPolynomial.aeval x.val).toRingHom)
    (isUnit_iff_ne_zero.mpr x.property)

lemma evaluate_poly (x : c.domain) (p : P) :
    c.evaluate x (algebraMap P _ p) = MvPolynomial.aeval x.val p :=
  IsLocalization.Away.lift_eq _ _ _

@[simp] lemma evaluate_coordinate (x : c.domain) (i : ι) : c.evaluate x (c.coordinate i) = x.val i := by
  simp [coordinate, evaluate_poly]

def ofHom (u : c.R →+* ℂ) : c.domain := ⟨fun i => u (c.coordinate i), by
  have h : (MvPolynomial.aeval (fun i => u (c.coordinate i))).toRingHom =
      u.comp (algebraMap P _) := by ext <;> simp [coordinate]
  refine (DFunLike.congr_fun h c.poly).trans_ne ?_
  exact ((IsLocalization.Away.algebraMap_isUnit c.poly).map u).ne_zero⟩

@[simp] lemma evaluate_ofHom (u : c.R →+* ℂ) : c.evaluate (c.ofHom u) = u :=
  c.hom_ext _ _ (c.evaluate_coordinate (c.ofHom u))

@[simp] lemma ofHom_evaluate (x : c.domain) : c.ofHom (c.evaluate x) = x :=
  Subtype.ext (funext (c.evaluate_coordinate x))

lemma continuous_evaluate (a : c.R) : Continuous (fun x => c.evaluate x a) := by
  obtain ⟨n, p, h⟩ := IsLocalization.Away.surj c.poly a
  have e (x : c.domain) : c.evaluate x a = MvPolynomial.aeval x.val p / MvPolynomial.aeval x.val c.poly ^ n := by
    apply (eq_div_iff (pow_ne_zero n x.property)).mpr
    simpa only [map_mul, map_pow, evaluate_poly] using congrArg (c.evaluate x) h
  simp_rw [e]
  exact ((continuous_aeval _).comp continuous_subtype_val).div
    (((continuous_aeval _).comp continuous_subtype_val).pow n)
    fun x => pow_ne_zero n x.property

abbrev toPoint : C(c.domain, (Sp c.R).pt ℂ) := ⟨_, Sp.continuous_pt_iff.mpr c.continuous_evaluate⟩

lemma nonempty_rationalHom : Nonempty (c.R →+* ℚ) := by
  obtain ⟨z, hz⟩ : ∃ z, c.poly.eval z ≠ 0 := by
    by_contra! h
    exact c.ne_zero (MvPolynomial.funext fun x => by simp [h])
  exact ⟨IsLocalization.Away.lift _ (isUnit_iff_ne_zero.mpr hz)⟩

def rationalHom : c.R →+* ℚ := c.nonempty_rationalHom.some

/-- Anchor at rational point. -/
def rationalPoint := c.ofHom ((algebraMap ℚ ℂ).comp c.rationalHom)

lemma evaluate_rationalPoint : c.evaluate c.rationalPoint = (algebraMap ℚ ℂ).comp c.rationalHom := c.evaluate_ofHom _

lemma powers_le_nonZeroDivisors : Submonoid.powers c.poly ≤ nonZeroDivisors P :=
  (Submonoid.powers_le ..).mpr (mem_nonZeroDivisors_of_ne_zero c.ne_zero)

instance : IsDomain c.R :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ c.powers_le_nonZeroDivisors

instance : IsIntegrallyClosed c.R :=
  isIntegrallyClosed_of_isLocalization _ _ c.powers_le_nonZeroDivisors

instance [Finite ι] : Algebra.FiniteType ℚ c.R := .trans (S := P) inferInstance inferInstance

section
variable (k : Type) [Field k] [Algebra (MvPolynomial ι ℚ) k] [IsFractionRing (MvPolynomial ι ℚ) k]

def genericHom : c.R →+* k :=
  IsLocalization.Away.lift c.poly (g := algebraMap P _) <|
    IsLocalization.map_units _ (⟨_, c.powers_le_nonZeroDivisors (Submonoid.mem_powers _)⟩ : nonZeroDivisors P)

lemma genericHom_poly (p : P) : c.genericHom k (algebraMap P _ p) = algebraMap P _ p :=
  IsLocalization.Away.lift_eq _ _ _

lemma genericHom_coordinate (i : ι) : c.genericHom k (c.coordinate i) = algebraMap P _ (MvPolynomial.X i) :=
  c.genericHom_poly k _

lemma genericHom_injective : Function.Injective (c.genericHom k) := by
  unfold genericHom IsLocalization.Away.lift
  rw [IsLocalization.lift_injective_iff]
  intros
  rw [(IsLocalization.injective _ c.powers_le_nonZeroDivisors).eq_iff, (IsFractionRing.injective P k).eq_iff]

variable {k}

def pointOfFractionEmbedding (s : k →+* ℂ) := c.ofHom (s.comp (c.genericHom k))

lemma pointOfFractionEmbedding_apply (s : k →+* ℂ) (i : ι) :
    (c.pointOfFractionEmbedding s).val i = s (algebraMap P _ (MvPolynomial.X i)) :=
  congrArg s (c.genericHom_coordinate k i)

lemma evaluate_pointOfFractionEmbedding (s : k →+* ℂ) :
    c.evaluate (c.pointOfFractionEmbedding s) = s.comp (c.genericHom k) := c.evaluate_ofHom _

lemma fractionEmbedding_ext (s t : k →+* ℂ) (h : s.comp (c.genericHom k) = t.comp (c.genericHom k)) : s = t :=
  IsLocalization.ringHom_ext (nonZeroDivisors P) (by
    rw [← show (c.genericHom k).comp (algebraMap P _) = algebraMap P _ from RingHom.ext (c.genericHom_poly k),
      ← RingHom.comp_assoc, h, RingHom.comp_assoc])

end

section
open Polynomial

def restrictToLine (x : c.domain) (d : ι → ℂ) : P →+* ℂ[X] :=
  MvPolynomial.eval₂Hom (algebraMap ℚ _) (fun i => Polynomial.C (x.val i) + X * Polynomial.C (d i))

lemma eval_restrictToLine (x : c.domain) (d : ι → ℂ) (p : P) (z : ℂ) :
    (c.restrictToLine x d p).eval z = MvPolynomial.aeval (x.val + z • d) p := by
  have h : (evalRingHom z).comp (c.restrictToLine x d) =
      (MvPolynomial.aeval (x.val + z • d)).toRingHom := by
    ext <;> simp [restrictToLine, -X_mul_C]
  exact RingHom.congr_fun h p

lemma mem_line_iff (x : c.domain) (d : ι → ℂ) (z : ℂ) :
    x.val + z • d ∈ c.domain ↔ (c.restrictToLine x d c.poly).eval z ≠ 0 := by
  rw [eval_restrictToLine]; rfl

instance : PathConnectedSpace c.domain := by
  refine ⟨⟨c.rationalPoint⟩, fun x y => ?_⟩
  let d := y.val - x.val
  let p := c.restrictToLine x d c.poly
  have hx : p.eval 0 ≠ 0 := (c.mem_line_iff x d 0).mp (by simp)
  have hy : p.eval 1 ≠ 0 := (c.mem_line_iff x d 1).mp (by simp [d])
  have h : p ≠ 0 := fun e => hx (by rw [e]; simp)
  have con := (finite_setOfPred_isRoot h).countable.isPathConnected_compl_of_one_lt_rank (by simp)
  have ct : Continuous (fun z : ℂ => x.val + z • d) := by fun_prop
  have step : JoinedIn c.domain (x.val + (0 : ℂ) • d) (x.val + (1 : ℂ) • d) := by
    refine ((con.joinedIn 0 hx 1 hy).map ct.continuousOn).mono ?_
    rintro _ ⟨z,hz,rfl⟩
    exact (c.mem_line_iff x d z).mpr hz
  exact (show JoinedIn c.domain x.val y.val by simpa [d] using step).joined_subtype

end

instance [Finite ι] : LocallyPathConnectedSpace c.domain :=
  c.isOpen_domain.locallyPathConnectedSpace

lemma mem_of_algebraicIndependent {x : ι → ℂ} (h : AlgebraicIndependent ℚ x) : x ∈ c.domain :=
  c.mem_domain.mpr <| (h.ne c.ne_zero).trans_eq (map_zero _)

lemma evaluate_injective {x : c.domain} (h : AlgebraicIndependent ℚ x.val) :
    Function.Injective (c.evaluate x) := by
  unfold evaluate IsLocalization.Away.lift
  rw [IsLocalization.lift_injective_iff]
  intros
  exact (IsLocalization.injective _ c.powers_le_nonZeroDivisors).eq_iff.trans h.eq_iff.symm

/-- A refinement by a possibly smaller principal open. We only
need refinements by taking multiples in the denominator. -/
def Refines (b : RationalPrincipalOpen ι) : Prop := b.poly ∣ c.poly

namespace Refines

variable {a b : RationalPrincipalOpen ι} {c}

lemma refl (a : RationalPrincipalOpen ι) : a.Refines a := dvd_refl _

lemma trans (h : c.Refines b) (g : b.Refines a) : c.Refines a := dvd_trans g h

variable (h : c.Refines b)

include h in
lemma subset : c.domain ⊆ b.domain := by
  intro x hx
  exact b.mem_domain.mpr (ne_zero_of_dvd_ne_zero (c.mem_domain.mp hx) (map_dvd _ h))

def inclusion : C(c.domain, b.domain) := ⟨Set.inclusion h.subset, continuous_inclusion _⟩

def localizationHom : b.R →+* c.R :=
  IsLocalization.Away.lift _ (g := algebraMap P c.R)
    (isUnit_of_dvd_unit (map_dvd _ h) (IsLocalization.Away.algebraMap_isUnit _))

lemma localizationHom_poly (p : P) : h.localizationHom (algebraMap P b.R p) = algebraMap P c.R p :=
  IsLocalization.Away.lift_eq _ _ _

@[simp] lemma localizationHom_coordinate (j) : h.localizationHom (b.coordinate j) = c.coordinate j := h.localizationHom_poly _

lemma evaluate_comp (x : c.domain) : (c.evaluate x).comp h.localizationHom = b.evaluate (h.inclusion x) :=
  b.hom_ext _ _ fun j => by rw [RingHom.comp_apply, localizationHom_coordinate, evaluate_coordinate, evaluate_coordinate]; rfl

lemma genericHom_comp (k : Type) [Field k] [Algebra P k] [IsFractionRing P k] :
    (c.genericHom k).comp h.localizationHom = b.genericHom k :=
  b.hom_ext _ _ fun j => by simp only [RingHom.comp_apply, localizationHom_coordinate, genericHom_coordinate]

end Refines

def inter (b : RationalPrincipalOpen ι) : RationalPrincipalOpen ι := ⟨c.poly * b.poly, mul_ne_zero c.ne_zero b.ne_zero⟩
lemma inter_refines_left (b : RationalPrincipalOpen ι) : (c.inter b).Refines c := dvd_mul_right _ _
lemma inter_refines_right (b : RationalPrincipalOpen ι) : (c.inter b).Refines b := dvd_mul_left _ _
lemma domain_inter (b : RationalPrincipalOpen ι) : (c.inter b).domain = c.domain ∩ b.domain := by
  ext
  simp only [Set.mem_inter_iff, mem_domain, inter, map_mul, mul_ne_zero_iff]

/-- Complex points agree with the analytification model. -/
def pointHomeomorph : c.domain ≃ₜ (Sp c.R).pt ℂ where
  toFun := c.toPoint
  continuous_toFun := c.toPoint.continuous
  invFun x := c.ofHom x.toRingHom
  left_inv x := by change c.ofHom (Sp.pt (c.evaluate x)).toRingHom = _; simp
  right_inv x := by change Sp.pt _ = x; simp
  continuous_invFun := by
    refine continuous_induced_rng.mpr (continuous_pi fun i => ?_)
    exact Sp.continuous_toRingHom_apply _ (c.coordinate i)

/-- The part visible from x by a straight segment within domain. -/
def visible (x : c.domain) : Set (ι → ℂ) := {y | segment ℝ x.val y ⊆ c.domain}

lemma visible_subset (x : c.domain) : c.visible x ⊆ c.domain :=
  fun _ h => h (right_mem_segment ..)

lemma visible_symm {x y : c.domain} (h : y.val ∈ c.visible x) : x.val ∈ c.visible y := by
  change segment ℝ _ _ ⊆ _
  rw [segment_symm]
  exact h

lemma starConvex_visible (x : c.domain) : StarConvex ℝ x.val (c.visible x) :=
  starConvex_iff_segment_subset.mpr fun _ hy _ hz =>
    Set.Subset.trans ((convex_segment _ _).segment_subset (left_mem_segment ..) hz) hy

lemma isOpen_visible (x : c.domain) : IsOpen (c.visible x) := by
  let f : (ι → ℂ) × unitInterval → (ι → ℂ) :=
    fun (y,t) => (1 - t.val) • x.val + t.val • y
  have hf : Continuous f := by unfold f; fun_prop
  have h : c.visible x = {y | ∀ t, f (y,t) ∈ c.domain} := by
    ext y
    constructor
    · exact fun hy t => hy ⟨_,_,sub_nonneg.mpr t.property.2,t.property.1,sub_add_cancel ..,rfl⟩
    · rintro hy z ⟨a,b,ha,hb,e,rfl⟩
      simpa [f, show 1-b=a by linarith] using hy ⟨b,hb,by linarith⟩
  rw [h]
  refine isOpen_iff_forall_mem_open.mpr fun y hy => ?_
  obtain ⟨V, W, o, -, hy', hw, g⟩ := generalized_tube_lemma
    (isCompact_singleton (x := y)) isCompact_univ (c.isOpen_domain.preimage hf)
    (by rintro ⟨z,t⟩ ⟨rfl,-⟩; exact hy t)
  exact ⟨V, fun _ h t => @g (_,t) ⟨h,hw trivial⟩, o, hy' rfl⟩

open Polynomial in
lemma dense_visible (x : c.domain) : Dense (c.visible x) := by
  intro y
  let d := y - x.val
  let f (t : ℝ) := x.val + (1 + (t:ℂ) * Complex.I) • d
  have hf : Continuous f := by unfold f; fun_prop
  let p := c.restrictToLine x d c.poly
  have hx : p.eval 0 ≠ 0 := (c.mem_line_iff x d 0).mp (by simp)
  have hp : p ≠ 0 := fun e => hx (by rw [e]; simp)
  let bad := (fun r : ℂ => r.im / r.re) '' {r | p.IsRoot r}
  have dense : Dense badᶜ := ((finite_setOfPred_isRoot hp).image _).countable.dense_compl ℝ
  have h : f '' badᶜ ⊆ c.visible x := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨a,b,-,-,e,rfl⟩
    have he : a • x.val + b • f t = x.val + ((b:ℂ) * (1 + t * Complex.I)) • d := by
      dsimp only [f]
      rw [smul_add, ← add_assoc, ← add_smul, e, one_smul,
        mul_smul, Complex.coe_smul]
    rw [he, mem_line_iff]
    intro eq
    by_cases hb : b = 0
    · exact hx (by simpa [hb] using eq)
    exact ht ⟨_,eq, by simp [mul_div_cancel_left₀ _ hb]⟩
  have he : f 0 = y := by simp [f,d]
  exact he ▸ closure_mono h (mem_closure_image hf.continuousAt (dense 0))

end RationalPrincipalOpen
end OAI.NumberTheory.Transcendence.IteratedPeriods
