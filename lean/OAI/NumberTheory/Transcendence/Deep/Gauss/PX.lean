module

public import OAI.NumberTheory.Transcendence.Deep.Gauss.Overfield
public import OAI.NumberTheory.Transcendence.Curves.Cover.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Ostrowski
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Gauss fields for vertical estimates

Setup shared by §V, §N, and consumers of the resulting estimates.

* `K p`: the completed Gauss field over ℚ for the p-adic norm.
* `C p`: a completed algebraic closure thereof.
* `D`: an algebraic closure of `RatFunc ℚ`.
* `Xk`, `Xc`, `Xd`: the variable.
* `Probe p`: embeddings of D in C preserving the variable.

Use `algebraMap` for scalar maps (rational function field, ℚ,
and for K and C also ℚ_p and ℤ_p). For any `Line ℚ` we have the
corresponding algebra structures for the coordinate ring,
defined via `Line.eval`.

Cautions:

* `K`, `C`, `D` are type names in namespace `OAI.NumberTheory.Transcendence.Deep.PX`;
  qualify them (particularly if opening `Polynomial`).
* As a general Mathlib diamond, on `RatFunc ℚ` the selected
  `Algebra ℚ` and `SMul ℚ` needn't match definitionally.
  We avoid depending on them here; use `RatFunc.C` for the constants.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.PX

open Curves Rat.AbsoluteValue

local notation "F" => RatFunc ℚ

variable (p : ℕ) [hp : Fact p.Prime]

theorem padic_apply (a : ℚ) : padic p a = ‖(a : ℚ_[p])‖ := (Padic.eq_padicNorm _).symm

theorem padic_nonarch : IsNonarchimedean (padic p) := by
  intro a b
  rw [padic_apply, padic_apply, padic_apply, Rat.cast_add]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem padic_nontrivial : ∃ a, 1 < padic p a := by
  refine ⟨(p : ℚ)⁻¹, ?_⟩
  rw [padic_apply, Rat.cast_inv, Rat.cast_natCast, norm_inv, Padic.norm_p, inv_inv]
  exact_mod_cast hp.1.one_lt

namespace Construction

structure Completed where
  carrier : Type
  [field : NontriviallyNormedField carrier]
  [ultra : IsUltrametricDist carrier]
  [complete : CompleteSpace carrier]
  [algebra : Algebra F carrier]
  norm (f : F) : ‖algebraMap F carrier f‖ = gaussAbs (padic p) (padic_nonarch p) f
  dense : DenseRange (algebraMap F carrier)

theorem nonempty_completed : Nonempty (Completed p) := by
  obtain ⟨K, _, _, _, i, hi, hd⟩ := Gauss.exists_completion _
    (nonarch_gaussAbs _ (padic_nonarch p)) (Gauss.gaussAbs_nontrivial _ _ (padic_nontrivial p))
  let := i.toAlgebra
  exact ⟨⟨K, hi, hd⟩⟩

def completed : Completed p := Classical.choice (nonempty_completed p)

end Construction

/-- Completed Gauss field. -/
def K : Type := (Construction.completed p).carrier

instance : NontriviallyNormedField (K p) := (Construction.completed p).field
instance : IsUltrametricDist (K p) := (Construction.completed p).ultra
instance : CompleteSpace (K p) := (Construction.completed p).complete
instance : Algebra F (K p) := (Construction.completed p).algebra
instance : CharZero (K p) :=
  (RingHom.charZero_iff (algebraMap F (K p)).injective).mp inferInstance

theorem norm_ratFunc (f : F) :
    ‖algebraMap F (K p) f‖ = gaussAbs (padic p) (padic_nonarch p) f :=
  (Construction.completed p).norm _

theorem dense_ratFunc : DenseRange (algebraMap F (K p)) := (Construction.completed p).dense

def Xk : K p := algebraMap F (K p) RatFunc.X

namespace Construction

structure Finished where
  carrier : Type
  [field : NontriviallyNormedField carrier]
  [ultra : IsUltrametricDist carrier]
  [complete : CompleteSpace carrier]
  [ac : IsAlgClosed carrier]
  [algebra : NormedAlgebra (K p) carrier]
  dense : Dense {x : carrier | IsAlgebraic (K p) x}

theorem nonempty_finished : Nonempty (Finished p) := by
  obtain ⟨Ω, _, _, _, _, _, hd⟩ := Gauss.exists_closure (K p)
  exact ⟨⟨Ω, hd⟩⟩

def finished : Finished p := Classical.choice (nonempty_finished p)

end Construction

/-- Completed algebraic closure of the Gauss field. -/
def C : Type := (Construction.finished p).carrier

instance : NontriviallyNormedField (C p) := (Construction.finished p).field
instance : IsUltrametricDist (C p) := (Construction.finished p).ultra
instance : CompleteSpace (C p) := (Construction.finished p).complete
instance : IsAlgClosed (C p) := (Construction.finished p).ac
instance : NormedAlgebra (K p) (C p) := (Construction.finished p).algebra
instance : Algebra F (C p) := Algebra.compHom (C p) (algebraMap F (K p))
instance : IsScalarTower F (K p) (C p) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
instance : CharZero (C p) :=
  (RingHom.charZero_iff (algebraMap F (C p)).injective).mp inferInstance

theorem dense_isAlgebraic : Dense {x : C p | IsAlgebraic (K p) x} :=
  (Construction.finished p).dense

def Xc : C p := algebraMap F (C p) RatFunc.X

@[simp] theorem map_Xk : algebraMap (K p) (C p) (Xk p) = Xc p := rfl

namespace Construction

structure Closure where
  carrier : Type
  [field : Field carrier]
  [algebra : Algebra F carrier]
  [ac : IsAlgClosure F carrier]

theorem nonempty_closure : Nonempty Closure := ⟨⟨AlgebraicClosure F⟩⟩

def closure : Closure := Classical.choice nonempty_closure

end Construction

/-- Fixed (abstract) algebraic closure of `RatFunc ℚ`. -/
def D : Type := Construction.closure.carrier

instance : Field D := Construction.closure.field
instance : Algebra F D := Construction.closure.algebra
instance : IsAlgClosure F D := Construction.closure.ac
instance : CharZero D := (RingHom.charZero_iff (algebraMap F D).injective).mp inferInstance

def Xd : D := algebraMap F D RatFunc.X

instance : IsAlgClosed D := IsAlgClosure.isAlgClosed F

/-- Embeddings over the field of rational functions. -/
abbrev Probe := D →ₐ[F] C p

@[simp] theorem probe_X (σ : Probe p) : σ Xd = Xc p := σ.commutes _

instance : Nonempty (Probe p) := ⟨IsAlgClosed.lift⟩

section Rational

open Polynomial

variable (E : Type*) [Field E] [CharZero E] [Algebra F E]

theorem map_ratFunc_C (a : ℚ) :
    algebraMap F E (RatFunc.C a) = algebraMap ℚ E a :=
  DFunLike.congr_fun
    (Subsingleton.elim ((algebraMap F E).comp RatFunc.C) (algebraMap ℚ E)) a

theorem map_ratFunc_poly (f : ℚ[X]) :
    algebraMap F E (algebraMap ℚ[X] F f) = aeval (algebraMap F E RatFunc.X) f := by
  suffices (algebraMap F E).comp (algebraMap ℚ[X] F) =
    (aeval (algebraMap F E RatFunc.X)).toRingHom from DFunLike.congr_fun this f
  exact ringHom_ext (by simp) (by simp)

theorem transcendental_ratFunc_X :
    Transcendental ℚ (algebraMap F E RatFunc.X) := by
  refine transcendental_iff_injective.mpr fun f g h ↦ ?_
  rw [← map_ratFunc_poly, ← map_ratFunc_poly] at h
  exact IsFractionRing.injective ℚ[X] F ((algebraMap F E).injective h)

variable {E}

omit [Algebra F E] in
theorem good (L : Line ℚ) {x : E} (hx : Transcendental ℚ x) :
    IsUnit (L.d.eval₂ (algebraMap ℚ E) x) :=
  isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (transcendental_iff_injective.mp hx)).mpr L.ne)

omit [Algebra F E] in
/-- The line algebra via evaluation at x. -/
abbrev lineAlgebra (L : Line ℚ) {x : E} (hx : Transcendental ℚ x) : Algebra L.R E :=
  (L.eval _ x (good L hx)).toRingHom.toAlgebra

end Rational

theorem transcendental_Xk : Transcendental ℚ (Xk p) := transcendental_ratFunc_X _
theorem transcendental_Xc : Transcendental ℚ (Xc p) := transcendental_ratFunc_X _
theorem transcendental_Xd : Transcendental ℚ Xd := transcendental_ratFunc_X _

@[simp] theorem Xd_ne : Xd ≠ 0 :=
  (map_ne_zero (algebraMap F D)).mpr RatFunc.X_ne_zero

section Line

variable (L : Line ℚ)

instance : Algebra L.R (K p) := lineAlgebra L (transcendental_Xk p)
instance : Algebra L.R (C p) := lineAlgebra L (transcendental_Xc p)
instance : Algebra L.R D := lineAlgebra L transcendental_Xd

@[simp] theorem map_tk : algebraMap L.R (K p) L.t = Xk p := L.eval_t ..
@[simp] theorem map_tc : algebraMap L.R (C p) L.t = Xc p := L.eval_t ..
@[simp] theorem map_td : algebraMap L.R D L.t = Xd := L.eval_t ..

theorem line_ext {R : Type*} [CommRing R] {f g : L.R →+* R}
    (h : f L.t = g L.t) : f = g :=
  let ef : Sol (f.comp (algebraMap ℚ L.R)) L.R := ⟨f, fun _ ↦ rfl⟩
  let eg : Sol (f.comp (algebraMap ℚ L.R)) L.R :=
    ⟨g, DFunLike.congr_fun (Subsingleton.elim (g.comp (algebraMap ℚ L.R)) _)⟩
  congrArg Sol.toRingHom (show ef = eg from L.sol_ext h)

instance : IsScalarTower L.R (K p) (C p) :=
  IsScalarTower.of_algebraMap_eq <| DFunLike.congr_fun <|
    line_ext L (g := (algebraMap (K p) (C p)).comp (algebraMap L.R (K p))) (by simp)

@[simp] theorem probe_line (σ : Probe p) (r : L.R) :
    σ (algebraMap L.R D r) = algebraMap L.R (C p) r := by
  have h : σ.toRingHom.comp (algebraMap L.R D) = algebraMap L.R (C p) := line_ext L (by simp)
  exact DFunLike.congr_fun h r

def Probe.onLine {p : ℕ} [Fact p.Prime] (σ : Probe p) : D →ₐ[L.R] C p :=
  { σ.toRingHom with commutes' := probe_line p L σ }

@[simp] theorem Probe.onLine_apply (σ : Probe p) (x : D) : σ.onLine L x = σ x := rfl

end Line

theorem isGauss_Xk : IsGauss (algebraMap ℚ (K p)) (Xk p) := by
  rw [Subsingleton.elim (algebraMap ℚ (K p)) ((algebraMap F (K p)).comp RatFunc.C)]
  exact IsGauss.of_evalRat _ _ _ (norm_ratFunc p)

theorem isGauss_Xc : IsGauss (algebraMap ℚ (C p)) (Xc p) := by
  rw [IsScalarTower.algebraMap_eq ℚ (K p) (C p)]
  exact (isGauss_Xk p).map _ (norm_algebraMap' _)

@[simp] theorem norm_Xk : ‖Xk p‖ = 1 := (isGauss_Xk p).norm_eq_one
@[simp] theorem norm_Xc : ‖Xc p‖ = 1 := (isGauss_Xc p).norm_eq_one
@[simp] theorem Xk_ne : Xk p ≠ 0 := (isGauss_Xk p).ne_zero
@[simp] theorem Xc_ne : Xc p ≠ 0 := (isGauss_Xc p).ne_zero

theorem evalRat_Xk : (isGauss_Xk p).evalRat = algebraMap F (K p) :=
  Gauss.rat_ext
    (fun a ↦ ((isGauss_Xk p).evalRat_C a).trans (map_ratFunc_C _ a).symm)
    (isGauss_Xk p).evalRat_X

theorem dense_evalRat : DenseRange (isGauss_Xk p).evalRat := evalRat_Xk p ▸ dense_ratFunc p

theorem norm_rat (a : ℚ) : ‖(a : K p)‖ = ‖(a : ℚ_[p])‖ := by
  change ‖algebraMap ℚ (K p) a‖ = _
  rw [← map_ratFunc_C, norm_ratFunc, gaussAbs_C, padic_apply]

theorem abs_discrete {x : K p} (hx : x ≠ 0) : ∃ n : ℤ, ‖x‖ = (p : ℝ) ^ n := by
  obtain ⟨a, ha⟩ := (isGauss_Xk p).norm_eq_const (a := x)
    ((isGauss_Xk p).mem_closedField.mpr (dense_evalRat p x))
  have he := ha.trans (norm_rat p a)
  have hn : (a : ℚ_[p]) ≠ 0 := norm_pos_iff.mp (he ▸ norm_pos_iff.mpr hx)
  exact ⟨_, he.trans (Padic.norm_eq_zpow_neg_valuation hn)⟩

theorem norm_p : ‖(p : K p)‖ = (p : ℝ)⁻¹ := by
  simpa only [Rat.cast_natCast, Padic.norm_p] using norm_rat p p

section Padic

theorem exists_normedAlgebra : Nonempty (NormedAlgebra ℚ_[p] (K p)) := by
  obtain ⟨j, hj, _⟩ := Gauss.exists_iso_extension (Rat.castHom ℚ_[p])
    (Padic.denseRange_ratCast p) (Rat.castHom (K p)) (norm_rat p)
  exact ⟨Gauss.normedAlgebra j hj⟩

instance : NormedAlgebra ℚ_[p] (K p) := Classical.choice (exists_normedAlgebra p)

instance : NormedAlgebra ℚ_[p] (C p) := NormedAlgebra.restrictScalars _ (K p) _
instance : IsScalarTower ℚ_[p] (K p) (C p) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance : Algebra ℤ_[p] (K p) := Algebra.compHom (K p) (algebraMap ℤ_[p] ℚ_[p])
instance : Algebra ℤ_[p] (C p) := Algebra.compHom (C p) (algebraMap ℤ_[p] ℚ_[p])
instance : IsScalarTower ℤ_[p] ℚ_[p] (K p) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
instance : IsScalarTower ℤ_[p] ℚ_[p] (C p) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
instance : IsScalarTower ℤ_[p] (K p) (C p) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

theorem isGauss_padic_Xk : IsGauss (algebraMap ℚ_[p] (K p)) (Xk p) := by
  apply (isGauss_Xk p).extend_closure
  intro a
  refine (Padic.denseRange_ratCast p).induction_on a
    (isClosed_closure.preimage (continuous_algebraMap _ _))
    (fun q ↦ subset_closure ⟨q, by simp⟩)

theorem isGauss_padic_Xc : IsGauss (algebraMap ℚ_[p] (C p)) (Xc p) := by
  rw [IsScalarTower.algebraMap_eq ℚ_[p] (K p) (C p)]
  exact (isGauss_padic_Xk p).map _ (norm_algebraMap' _)

end Padic

section Ext

variable {R : Type*} [Ring R]

theorem ratFunc_ext {f g : F →+* R} (h : f RatFunc.X = g RatFunc.X) : f = g :=
  Gauss.rat_ext
    (DFunLike.congr_fun (Subsingleton.elim (f.comp RatFunc.C) (g.comp RatFunc.C))) h

/-- Continuous homomorphisms from the completed Gauss field
are determined by the variable's image. -/
theorem K_ext [TopologicalSpace R] [T2Space R] {f g : K p →+* R}
    (hf : Continuous f) (hg : Continuous g) (h : f (Xk p) = g (Xk p)) :
    f = g := by
  apply DFunLike.coe_injective
  exact (dense_ratFunc p).equalizer hf hg <| congrArg DFunLike.coe
    (show f.comp (algebraMap F (K p)) = g.comp (algebraMap F (K p)) from ratFunc_ext h)

/-- Make a ring homomorphism into a probe. -/
def Probe.ofHom (σ : D →+* C p) (h : σ Xd = Xc p) : Probe p :=
  { σ with commutes' :=
      DFunLike.congr_fun (ratFunc_ext (f := σ.comp (algebraMap F D)) h) }

@[simp] theorem Probe.ofHom_apply (σ : D →+* C p) (h) (x) : Probe.ofHom p σ h x = σ x := rfl

end Ext

end OAI.NumberTheory.Transcendence.Deep.PX
