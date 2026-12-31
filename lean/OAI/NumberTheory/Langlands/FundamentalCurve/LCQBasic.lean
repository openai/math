module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# The algebra LCQ on an affine test

Locally constant rational functions on Spec with the sup norm; used for
bills and symbols in sections 57 onwards of Paper 2.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Continuous real functions on Spec. -/
abbrev Reals (R : Type) [CommRing R] := C(PrimeSpectrum R, ℝ)

namespace Reals

/-- Precomposition along Spec. -/
def map (f : R →+* S) : Reals R →ₐ[ℝ] Reals S :=
  ContinuousMap.compRightAlgHom ℝ ℝ ⟨_, PrimeSpectrum.continuous_comap f⟩

@[simp] lemma map_apply (f : R →+* S) (a : Reals R) (x : PrimeSpectrum S) :
    map f a x = a (PrimeSpectrum.comap f x) := rfl

@[simp] lemma map_id (a : Reals R) : map (RingHom.id R) a = a := by
  ext; rw [map_apply, PrimeSpectrum.comap_id]

@[simp] lemma map_comp (f : R →+* S) (g : S →+* T) (a : Reals R) :
    map (g.comp f) a = map g (map f a) := by
  ext; simp only [map_apply, PrimeSpectrum.comap_comp, Function.comp_apply]

lemma norm_map_le (f : R →+* S) (a : Reals R) : ‖map f a‖ ≤ ‖a‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 (fun _ => a.norm_coe_le_norm _)

end Reals

/-- Locally constant rational functions on Spec. -/
def LCQ (R : Type) [CommRing R] : Type := LocallyConstant (PrimeSpectrum R) ℚ

namespace LCQ

instance : FunLike (LCQ R) (PrimeSpectrum R) ℚ := by unfold LCQ; infer_instance
instance : CommRing (LCQ R) := by unfold LCQ; infer_instance
instance : Algebra ℚ (LCQ R) :=
  LocallyConstant.instAlgebra (X := PrimeSpectrum R) (Y := ℚ) (R := ℚ)

@[ext] lemma ext {a b : LCQ R} (h : ∀ x, a x = b x) : a = b := DFunLike.ext _ _ h

lemma isLocallyConstant (a : LCQ R) : IsLocallyConstant (⇑a) :=
  LocallyConstant.isLocallyConstant a

lemma range_finite (a : LCQ R) : (Set.range a).Finite :=
  a.isLocallyConstant.range_finite

/-- Bundle a locally constant function. -/
def mk (f : PrimeSpectrum R → ℚ) (h : IsLocallyConstant f) : LCQ R := ⟨f, h⟩

@[simp] lemma mk_apply (f : PrimeSpectrum R → ℚ) (h : IsLocallyConstant f) (x : PrimeSpectrum R) :
    mk f h x = f x := rfl

section

variable (x : PrimeSpectrum R) (a b : LCQ R)

/-- Evaluation at a prime. -/
def eval (x : PrimeSpectrum R) : LCQ R →ₐ[ℚ] ℚ := LocallyConstant.evalₐ (Y := ℚ) ℚ x

@[simp] lemma eval_apply : eval x a = a x := rfl

@[simp] lemma zero_apply : (0 : LCQ R) x = 0 := rfl
@[simp] lemma one_apply : (1 : LCQ R) x = 1 := rfl
@[simp] lemma add_apply : (a + b) x = a x + b x := rfl
@[simp] lemma mul_apply : (a * b) x = a x * b x := rfl
@[simp] lemma neg_apply : (-a) x = -a x := rfl
@[simp] lemma sub_apply : (a - b) x = a x - b x := rfl
@[simp] lemma smul_apply (q : ℚ) : (q • a) x = q • a x := rfl
@[simp] lemma algebraMap_apply (q : ℚ) : algebraMap ℚ (LCQ R) q x = q := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → LCQ R) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := map_sum (eval x) f s

end

/-- Precomposition along Spec. -/
def map (f : R →+* S) : LCQ R →ₐ[ℚ] LCQ S :=
  LocallyConstant.comapₐ (Z := ℚ) ℚ ⟨_, PrimeSpectrum.continuous_comap f⟩

@[simp] lemma map_apply (f : R →+* S) (a : LCQ R) (x : PrimeSpectrum S) :
    map f a x = a (PrimeSpectrum.comap f x) := rfl

@[simp] lemma map_id (a : LCQ R) : map (RingHom.id R) a = a := by
  ext; rw [map_apply, PrimeSpectrum.comap_id]

@[simp] lemma map_comp (f : R →+* S) (g : S →+* T) (a : LCQ R) :
    map (g.comp f) a = map g (map f a) := by
  ext; simp only [map_apply, PrimeSpectrum.comap_comp, Function.comp_apply]

/-- Inclusion in the continuous reals. -/
def toReal : LCQ R →ₐ[ℚ] Reals R where
  toFun a := ⟨_, (a.isLocallyConstant.comp (fun q => (q:ℝ))).continuous⟩
  map_one' := ContinuousMap.ext fun _ => Rat.cast_one
  map_mul' _ _ := ContinuousMap.ext fun _ => Rat.cast_mul _ _
  map_zero' := ContinuousMap.ext fun _ => Rat.cast_zero
  map_add' _ _ := ContinuousMap.ext fun _ => Rat.cast_add _ _
  commutes' _ := ContinuousMap.ext fun _ => rfl

@[simp] lemma toReal_apply (a : LCQ R) (x : PrimeSpectrum R) :
    toReal a x = (a x : ℝ) := rfl

lemma toReal_injective : Function.Injective (toReal (R := R)) := by
  intro a b h
  ext x
  apply_fun (· x) at h
  simpa only [toReal_apply, Rat.cast_inj] using h

@[simp] lemma map_toReal (f : R →+* S) (a : LCQ R) :
    Reals.map f (toReal a) = toReal (map f a) := rfl

instance : NormedCommRing (LCQ R) := .induced _ _ _ toReal_injective

instance : NormedAlgebra ℚ (LCQ R) := .induced _ _ _ toReal

@[simp] lemma norm_toReal (a : LCQ R) : ‖toReal a‖ = ‖a‖ := rfl

lemma norm_map_le (f : R →+* S) (a : LCQ R) : ‖map f a‖ ≤ ‖a‖ :=
  Reals.norm_map_le f (toReal a)

lemma norm_le (a : LCQ R) {c : ℝ} (hc : 0 ≤ c) : ‖a‖ ≤ c ↔ ∀ x, ‖a x‖ ≤ c := by
  simpa only [toReal_apply, norm_toReal, Rat.norm_cast_real] using (toReal a).norm_le hc

lemma norm_apply_le (a : LCQ R) (x : PrimeSpectrum R) : ‖a x‖ ≤ ‖a‖ :=
  (a.norm_le (norm_nonneg _)).mp le_rfl x

instance : Algebra (LCQ R) (Reals R) := toReal.toRingHom.toAlgebra

lemma algebraMap_eq_toReal (a : LCQ R) :
    algebraMap (LCQ R) (Reals R) a = toReal a := rfl

lemma smul_reals_apply (a : LCQ R) (b : Reals R) (x : PrimeSpectrum R) :
    (a • b) x = a x • b x := by
  change (a x : ℝ) * _ = _
  rw [Rat.smul_def]

end LCQ

lemma Reals.map_lcq_smul (f : R →+* S) (a : LCQ R) (b : Reals R) :
    map f (a • b) = LCQ.map f a • map f b := rfl

end OAI.NumberTheory.Langlands.FundamentalCurve
