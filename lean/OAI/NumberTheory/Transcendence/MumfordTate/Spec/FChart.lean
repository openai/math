module

public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.Analysis.Normed.Module.Connected

/-! # Specialization chart

For the specialization consequence (P1 §G). Work over a nonempty rational
principal open; this file sets up its ring and basic analytic geometry.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

/-- A nonempty rational principal open. -/
structure Chart (r : ℕ) where
  poly : MvPolynomial (Fin r) ℚ
  ne_zero : poly ≠ 0

abbrev FracPol (r : ℕ) := FractionRing (MvPolynomial (Fin r) ℚ)

namespace Chart

open AlgebraicGeometry

variable {r : ℕ} (c : Chart r)
local notation "P" => MvPolynomial (Fin r) ℚ

abbrev R : Type := Localization.Away c.poly

def f : MvPolynomial (Fin r) ℂ := c.poly.map (algebraMap ℚ ℂ)

abbrev U := {x : Fin r → ℂ | c.f.eval x ≠ 0}

lemma f_ne : c.f ≠ 0 := by
  unfold f
  exact (MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).ne
    c.ne_zero |>.trans_eq (map_zero _)

lemma openU : IsOpen {x : Fin r → ℂ | c.f.eval x ≠ 0} :=
  isOpen_ne_fun c.f.continuous_eval continuous_const

def t (i : Fin r) := algebraMap P c.R (MvPolynomial.X i)

lemma hom_ext {A : Type} [CommRing A] (u v : c.R →+* A)
    (h : ∀ i, u (c.t i) = v (c.t i)) : u = v := by
  apply IsLocalization.ringHom_ext (Submonoid.powers c.poly)
  ext : 1
  · exact Subsingleton.elim ..
  · exact h _

def ev (x : c.U) : c.R →+* ℂ :=
  IsLocalization.Away.lift c.poly (g := (MvPolynomial.eval x.val).comp
    (MvPolynomial.map (algebraMap ℚ ℂ))) (isUnit_iff_ne_zero.mpr x.property)

lemma ev_poly (x : c.U) (p : P) :
    c.ev x (algebraMap P _ p) = (p.map (algebraMap ℚ ℂ)).eval x.val :=
  IsLocalization.Away.lift_eq _ _ _

@[simp] lemma ev_t (x : c.U) (i : Fin r) : c.ev x (c.t i) = x.val i := by
  simp [t, ev_poly]

def loc (u : c.R →+* ℂ) : c.U := ⟨fun i => u (c.t i), by
  have h : (MvPolynomial.eval (fun i => u (c.t i))).comp (MvPolynomial.map (algebraMap ℚ ℂ)) =
      u.comp (algebraMap P _) := by ext <;> simp [t]
  refine (DFunLike.congr_fun h c.poly).trans_ne ?_
  exact ((IsLocalization.Away.algebraMap_isUnit c.poly).map u).ne_zero⟩

@[simp] lemma ev_loc (u : c.R →+* ℂ) : c.ev (c.loc u) = u :=
  c.hom_ext _ _ (c.ev_t (c.loc u))

@[simp] lemma loc_ev (x : c.U) : c.loc (c.ev x) = x :=
  Subtype.ext (funext (c.ev_t x))

lemma continuous_ev (a : c.R) : Continuous (fun x => c.ev x a) := by
  obtain ⟨n,p,h⟩ := IsLocalization.Away.surj c.poly a
  have e (x : c.U) : c.ev x a = (p.map (algebraMap ℚ ℂ)).eval x.val / (c.f.eval x.val) ^ n := by
    apply (eq_div_iff (pow_ne_zero n x.property)).mpr
    simpa only [map_mul, map_pow, ev_poly, f] using congrArg (c.ev x) h
  simp_rw [e]
  exact ((MvPolynomial.continuous_eval _).comp continuous_subtype_val).div
    ((c.f.continuous_eval.comp continuous_subtype_val).pow n)
    fun x => pow_ne_zero n x.property

abbrev base : C(c.U, (Sp c.R).pt ℂ) := ⟨_, Sp.continuous_pt_iff.mpr c.continuous_ev⟩

lemma exists_rat : Nonempty (c.R →+* ℚ) := by
  obtain ⟨z, hz⟩ : ∃ z, c.poly.eval z ≠ 0 := by
    by_contra! h
    exact c.ne_zero (MvPolynomial.funext fun x => by simp [h])
  exact ⟨IsLocalization.Away.lift _ (isUnit_iff_ne_zero.mpr hz)⟩

def rat : c.R →+* ℚ := c.exists_rat.some

/-- Anchor at rational point. -/
def a := c.loc ((algebraMap ℚ ℂ).comp c.rat)

lemma ev_a : c.ev c.a = (algebraMap ℚ ℂ).comp c.rat := c.ev_loc _

lemma nzd : Submonoid.powers c.poly ≤ nonZeroDivisors P :=
  (Submonoid.powers_le ..).mpr (mem_nonZeroDivisors_of_ne_zero c.ne_zero)

instance : IsDomain c.R :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ c.nzd

instance : IsIntegrallyClosed c.R :=
  isIntegrallyClosed_of_isLocalization _ _ c.nzd

instance : Algebra.FiniteType ℚ c.R := .trans (S := P) inferInstance inferInstance

lemma dense_loc {K : Type} [Field K] [CharZero K] (s : K →+* ℂ) (hs : DenseRange s) :
    Dense {x : c.U | ∃ u : c.R →+* K, s.comp u = c.ev x} := by
  apply (Dense.preimage (DenseRange.piMap (fun _ => hs))
    c.openU.isOpenMap_subtype_val).mono
  rintro x ⟨z, hz⟩
  let g := MvPolynomial.eval₂Hom (algebraMap ℚ K) z
  have hg : s.comp g = (c.ev x).comp (algebraMap P c.R) := by
    ext : 1
    · exact Subsingleton.elim ..
    · rename_i i
      simp only [g, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      exact (congrFun hz i).trans (c.ev_t x i).symm
  have hu : IsUnit (g c.poly) := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply ((IsLocalization.Away.algebraMap_isUnit c.poly).map (c.ev x)).ne_zero
    simpa [h] using RingHom.congr_fun hg.symm c.poly
  refine ⟨IsLocalization.Away.lift _ hu, ?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers c.poly)
  rwa [RingHom.comp_assoc, IsLocalization.Away.lift_comp]

open IntermediateField Complex in
lemma dense_numberField :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (s : K →+* ℂ), DenseRange s := by
  let K := ℚ⟮I⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional (Complex.isIntegral_I ℚ)
  have : NumberField K := {}
  refine ⟨K, _, ‹_›, K.val.toRingHom, ?_⟩
  -- As for algebraically closed fields in Geo.An.SolDense
  let F (x : ℝ × ℝ) : ℂ := x.1 + x.2 * I
  have hf : Function.Surjective F := fun z => ⟨(z.re,z.im), re_add_im z⟩
  refine Dense.mono ?_ (hf.denseRange.dense_image (by unfold F; fun_prop)
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast))
  rintro _ ⟨_,⟨⟨a,b⟩,rfl⟩,rfl⟩
  exact ⟨a + b * (⟨I, mem_adjoin_simple_self ℚ I⟩ : K), by simp [F]⟩

def gen : c.R →+* FracPol r :=
  IsLocalization.Away.lift c.poly (g := algebraMap P _) <|
    IsLocalization.map_units _ (⟨_, c.nzd (Submonoid.mem_powers _)⟩ : nonZeroDivisors P)

lemma gen_poly (p : P) : c.gen (algebraMap P _ p) = algebraMap P _ p :=
  IsLocalization.Away.lift_eq _ _ _

lemma gen_t (i : Fin r) : c.gen (c.t i) = algebraMap P _ (MvPolynomial.X i) :=
  c.gen_poly _

lemma gen_injective : Function.Injective c.gen := by
  unfold gen IsLocalization.Away.lift
  rw [IsLocalization.lift_injective_iff]
  intros
  rw [(IsLocalization.injective _ c.nzd).eq_iff, (IsFractionRing.injective P (FracPol r)).eq_iff]

def gener (s : FracPol r →+* ℂ) := c.loc (s.comp c.gen)

lemma gener_val (s : FracPol r →+* ℂ) (i : Fin r) :
    (c.gener s).val i = s (algebraMap P _ (MvPolynomial.X i)) :=
  congrArg s (c.gen_t i)

lemma ev_gener (s : FracPol r →+* ℂ) :
    c.ev (c.gener s) = s.comp c.gen := c.ev_loc _

lemma gener_ext (s t : FracPol r →+* ℂ) (h : s.comp c.gen = t.comp c.gen) : s = t :=
  IsLocalization.ringHom_ext (nonZeroDivisors P) (by
    rw [← show c.gen.comp (algebraMap P _) = algebraMap P _ from RingHom.ext c.gen_poly,
      ← RingHom.comp_assoc, h, RingHom.comp_assoc])

open Polynomial

def onLine (x : c.U) (d : Fin r → ℂ) : P →+* ℂ[X] :=
  MvPolynomial.eval₂Hom (algebraMap ℚ _) (fun i => Polynomial.C (x.val i) + X * Polynomial.C (d i))

lemma eval_onLine (x : c.U) (d : Fin r → ℂ) (p : P) (z : ℂ) :
    (c.onLine x d p).eval z = (p.map (algebraMap ℚ ℂ)).eval (x.val + z • d) := by
  have h : (evalRingHom z).comp (c.onLine x d) =
      (MvPolynomial.eval (x.val + z • d)).comp (MvPolynomial.map (algebraMap ℚ ℂ)) := by
    ext <;> simp [onLine, -X_mul_C]
  exact RingHom.congr_fun h p

lemma mem_line (x : c.U) (d : Fin r → ℂ) (z : ℂ) :
    x.val + z • d ∈ c.U ↔ (c.onLine x d c.poly).eval z ≠ 0 := by
  rw [eval_onLine]; rfl

instance : PathConnectedSpace c.U := by
  refine ⟨⟨c.a⟩, fun x y => ?_⟩
  let d := y.val - x.val
  let p := c.onLine x d c.poly
  have hx : p.eval 0 ≠ 0 := (c.mem_line x d 0).mp (by simp)
  have hy : p.eval 1 ≠ 0 := (c.mem_line x d 1).mp (by simp [d])
  have h : p ≠ 0 := fun e => hx (by rw [e]; simp)
  have con := (Polynomial.finite_setOfPred_isRoot h).countable.isPathConnected_compl_of_one_lt_rank (by simp)
  have ct : Continuous (fun z : ℂ => x.val + z • d) := by fun_prop
  have step : JoinedIn c.U (x.val + (0 : ℂ) • d) (x.val + (1 : ℂ) • d) := by
    refine ((con.joinedIn 0 hx 1 hy).map ct.continuousOn).mono ?_
    rintro _ ⟨z,hz,rfl⟩
    exact (c.mem_line x d z).mpr hz
  exact (show JoinedIn c.U x.val y.val by simpa [d] using step).joined_subtype

end Chart
end OAI.NumberTheory.Transcendence.MumfordTate.Spec
