module
public import OAI.NumberTheory.RankCircuits.XL.North.Sky
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-! # Global and local Galois choices for XL -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

abbrev GQ := Gal(QB/ℚ)
abbrev GLoc := Gal(QL p/ℚ_[p])

def resC : Gal(ℂ/ℚ) →* GQ := AlgEquiv.restrictNormalHom QB

lemma arch_resC (g : Gal(ℂ/ℚ)) (x : QB) : arch (resC g x) = g (arch x) :=
  g.restrictNormal_commutes QB x

def loc : GLoc p →* GQ := (AlgEquiv.restrictNormalHom QB).comp (AlgEquiv.restrictScalarsHom ℚ)

lemma via_loc (g : GLoc p) (x : QB) : via p (loc p g x) = g (via p x) :=
  (g.restrictScalars ℚ).restrictNormal_commutes QB x

@[expose] def conjInf : GQ := resC (Complex.conjAe.restrictScalars ℚ)

open scoped ComplexConjugate in
lemma arch_conjInf (x : QB) : arch (conjInf x) = conj (arch x) :=
  arch_resC (Complex.conjAe.restrictScalars ℚ) x

lemma conjInf_sq : conjInf ^ 2 = 1 := by
  ext x
  apply arch.injective
  simp [pow_two, arch_conjInf]

section Krull
variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

lemma eventually_eval (g : Gal(L/K)) (x : L) : ∀ᶠ h : Gal(L/K) in 𝓝 g, h x = g x := by
  let S : Set Gal(L/K) := MulAction.stabilizer Gal(L/K) x
  have ho : IsOpen S := stabilizer_isOpen_of_isIntegral x
  have hj : g⁻¹ * g ∈ S := by rw [inv_mul_cancel]; exact Subgroup.one_mem _
  apply ((continuous_const.mul continuous_id).continuousAt.eventually (ho.eventually_mem hj)).mono
  intro h (he : g⁻¹ (h x) = x)
  simpa using congrArg g he

lemma locally_eval (x : L) : IsLocallyConstant (fun g : Gal(L/K) => g x) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr (fun g => eventually_eval K g x)

end Krull

lemma norm_gloc {p : Nat.Primes} (g : GLoc p) (x : QL p) : ‖g x‖ = ‖x‖ := by
  simpa only [NormedAlgebra.norm_eq_spectralNorm ℚ_[p]] using (spectralNorm_eq_of_equiv g x).symm

open Polynomial in
lemma descends (K : Type*) {L : Type*} [Field K] [Field L] [IsAlgClosed K] [Algebra K L]
    {x : L} (h : IsAlgebraic K x) : ∃ y, algebraMap K L y = x := by
  obtain ⟨f, hf, he⟩ := h
  exact (IsAlgClosed.splits f).mem_range_of_isRoot hf (by simpa [IsRoot, eval_map, aeval_def] using he)

section zeta
open Real

private lemma zeta_exists (n : ℕ) : ∃ x, arch x = Complex.exp (2*π*Complex.I/n) := by
  obtain rfl | hn := eq_or_ne n 0
  · exact ⟨1, by simp⟩
  exact descends QB (((Complex.isPrimitiveRoot_exp n hn).isIntegral
    (Nat.pos_of_ne_zero hn)).tower_top).isAlgebraic

def zeta (n : ℕ) : QB := (zeta_exists n).choose

lemma arch_zeta (n : ℕ) : arch (zeta n) = Complex.exp (2*π*Complex.I/n) :=
  (zeta_exists n).choose_spec

lemma primitive_zeta {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (zeta n) n := by
  refine IsPrimitiveRoot.of_map_of_injective ?_ arch.injective
  rw [arch_zeta]
  exact Complex.isPrimitiveRoot_exp n hn

lemma zeta_pow {m : ℕ} (hm : m ≠ 0) (n : ℕ) : zeta (m*n) ^ m = zeta n := by
  apply arch.injective
  rw [map_pow, arch_zeta, arch_zeta, ← Complex.exp_nat_mul, Nat.cast_mul]
  congr 1
  field_simp

end zeta

def cycl : GQ →* ℤ_[p]ˣ := (cyclotomicCharacter QB p).comp (MulSemiringAction.toRingAut GQ QB)

lemma continuous_cycl : Continuous (cycl p) := cyclotomicCharacter.continuous ..

lemma cycl_pow (g : GQ) {n : ℕ} {x : QB} (hx : x ^ (p : ℕ) ^ n = 1) :
    g x = x ^ (PadicInt.toZModPow n (cycl p g : ℤ_[p])).val :=
  by
    have (i : ℕ) : HasEnoughRootsOfUnity QB ((p : ℕ)^i) :=
      ⟨⟨_, primitive_zeta (pow_ne_zero i p.2.ne_zero)⟩, inferInstance⟩
    exact cyclotomicCharacter.spec p g x hx

@[expose] def cycl₁ : GQ →* (ZMod p)ˣ :=
  (Units.map PadicInt.toZMod.toMonoidHom).comp (cycl p)

lemma cycl₁_val (g : GQ) : (cycl₁ p g : ZMod p) = PadicInt.toZMod (cycl p g : ℤ_[p]) := by rfl

lemma continuous_gal {K L A : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [TopologicalSpace A] {f : A → Gal(L/K)}
    (h : ∀ (a : A) (x : L), ∀ᶠ b in 𝓝 a, f b x = f a x) : Continuous f := by
  let : TopologicalSpace L := ⊥
  let : DiscreteTopology L := ⟨rfl⟩
  let i (g : Gal(L/K)) : L → L := g
  have hi : IsEmbedding i :=
    ((continuous_pi fun x => (locally_eval K x).continuous).isClosedEmbedding
      DFunLike.coe_injective).isEmbedding
  exact hi.continuous_iff.mpr (continuous_pi fun x => ((IsLocallyConstant.iff_eventually_eq _).mpr
    (fun a => h a x)).continuous)

lemma continuous_loc : Continuous (loc p) := by
  apply continuous_gal
  intro g x
  filter_upwards [eventually_eval _ g (via p x)] with h hh
  exact (via p).injective (by rwa [via_loc, via_loc])

section reduction
variable {p : ℕ} [hp : Fact p.Prime]

lemma local_padic_image {R : Type*} [Ring R] (f : ℤ_[p] →+* R)
    (n : ℕ) (h : (p : R)^n = 0) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  have : 0 < p := hp.out.pos
  filter_upwards [Metric.ball_mem_nhds x (show 0 < (p : ℝ)^(-(n : ℤ)) by positivity)] with y hy
  rw [← sub_eq_zero, ← map_sub]
  rw [Metric.mem_ball, dist_eq_norm] at hy
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).mp hy.le)
  rw [hz, map_mul, map_pow, map_natCast, h, zero_mul]

lemma continuous_toZMod : Continuous (PadicInt.toZMod (p := p)) :=
  (local_padic_image _ 1 (by simp)).continuous

lemma continuous_toZModPow (n : ℕ) : Continuous (PadicInt.toZModPow (p := p) n) :=
  (local_padic_image _ n (by rw [← Nat.cast_pow]; simp)).continuous

end reduction

lemma continuous_cycl₁ : Continuous (cycl₁ p) :=
  (Units.continuous_map (f := PadicInt.toZMod.toMonoidHom) continuous_toZMod).comp (continuous_cycl p)

@[expose] def cyclHat : GQ →* (∀ p : Nat.Primes, ℤ_[p]ˣ) where
  toFun g p := cycl p g
  map_one' := funext fun p => map_one (cycl p)
  map_mul' g h := funext fun p => map_mul (cycl p) g h

lemma cyclHat_apply (g : GQ) : cyclHat g p = cycl p g := by rfl

lemma continuous_cyclHat : Continuous cyclHat := continuous_pi continuous_cycl

section ram
variable (D : ℝ → Prop) (r : ℝ → ℝ) (hr : ∀ t, D t → 0 < r t)
include hr

private def shade : Subgroup (GLoc p) where
  carrier := {g | ∀ x : QL p, D ‖x‖ → ‖g x - x‖ < r ‖x‖}
  one_mem' x h := by simpa using hr _ h
  mul_mem' := by
    intro g h hg hh x hx
    have hw := hg (h x) (by rwa [norm_gloc])
    rw [norm_gloc] at hw
    rw [AlgEquiv.mul_apply, ← sub_add_sub_cancel (g _) (h x) x]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hw (hh x hx))
  inv_mem' := by
    intro g hg x hx
    have hw := hg (g⁻¹ x) (by rwa [norm_gloc])
    rw [norm_sub_rev]
    simpa [norm_gloc] using hw

private lemma shade_normal : (shade p D r hr).Normal := by
  constructor
  intro g hg h x hx
  have hw := hg (h⁻¹ x) (by rwa [norm_gloc])
  rw [norm_gloc, ← norm_gloc h (_ - _)] at hw
  simpa using hw

private lemma shade_closed : IsClosed (shade p D r hr : Set (GLoc p)) := by
  change IsClosed {g : GLoc p | ∀ x, D ‖x‖ → ‖g x - x‖ < r ‖x‖}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun x => ⟨locally_eval _ x {y | D ‖x‖ → ‖y - x‖ < r ‖x‖}ᶜ⟩

end ram

def inertia : Subgroup (GLoc p) := shade p (· ≤ 1) (fun _ => 1) (fun _ _ => one_pos)

lemma mem_inertia_iff {g : GLoc p} : g ∈ inertia p ↔ ∀ x, ‖x‖ ≤ 1 → ‖g x - x‖ < 1 := by
  exact Iff.rfl

def wild : Subgroup (GLoc p) := shade p (0 < ·) id (fun _ h => h)

lemma mem_wild_iff {g : GLoc p} : g ∈ wild p ↔ ∀ x, x ≠ 0 → ‖g x - x‖ < ‖x‖ := by
  simpa only [norm_pos_iff] using
    (show g ∈ wild p ↔ ∀ x, 0 < ‖x‖ → ‖g x - x‖ < ‖x‖ from Iff.rfl)

instance : (inertia p).Normal := shade_normal ..

lemma isClosed_inertia : IsClosed (inertia p : Set (GLoc p)) := shade_closed ..

instance : CompactSpace (inertia p) := isCompact_iff_compactSpace.mp (isClosed_inertia p).isCompact

instance : (wild p).Normal := shade_normal ..

lemma isClosed_wild : IsClosed (wild p : Set (GLoc p)) := shade_closed ..

instance : CompactSpace (wild p) := isCompact_iff_compactSpace.mp (isClosed_wild p).isCompact

lemma wild_le_inertia : wild p ≤ inertia p := by
  intro g hg
  refine (mem_inertia_iff p).mpr fun x hx => ?_
  obtain rfl | h := eq_or_ne x 0
  · simp
  exact ((mem_wild_iff p).mp hg x h).trans_le hx

/-- Action on residue is arithmetic Frobenius. -/
@[expose] def Froben (g : GLoc p) : Prop :=
  ∀ x, ‖x‖ ≤ 1 → ‖g x - x ^ (p : ℕ)‖ < 1

/-- Choice properties, simultaneously for a Frobenius and a tame inertia generator. -/
structure PairSpec (f t : GLoc p) : Prop where
  froben : Froben p f
  mem : t ∈ inertia p
  period (x : QL p) : ∃ n : ℕ, ¬(p : ℕ) ∣ n ∧ (t ^ n) x = x
  root (n : ℕ) (hn : ¬(p : ℕ) ∣ n) (x : QL p) (hx : x ^ n = (p : ℕ)) :
    t x = via p (zeta n) * x
  comm : f * t = t ^ (p : ℕ) * f

private def pair : GLoc p × GLoc p :=
  Classical.epsilon fun z => PairSpec p z.1 z.2

def frob : GLoc p := (pair p).1

def tau : GLoc p := (pair p).2

lemma pair_spec_of_exists (h : ∃ f t, PairSpec p f t) : PairSpec p (frob p) (tau p) := by
  obtain ⟨f, t, ht⟩ := h
  exact Classical.epsilon_spec (show ∃ z : GLoc p × GLoc p, PairSpec p z.1 z.2 from ⟨(f,t), ht⟩)

/-- Exponent of tame action for inertia elements (zero outside inertia,
and at inadmissible levels). -/
@[expose] def tame (n : ℕ) (g : GLoc p) : ZMod n := by
  classical
  exact if ¬(p : ℕ) ∣ n ∧ g ∈ inertia p then
    Classical.epsilon fun a : ZMod n =>
      ∀ x : QL p, x ^ n = (p : ℕ) → g x = via p (zeta n) ^ a.val * x
  else 0

/-- A Chebotarev interface: conjugates of Frobenii away from any finite set are dense. -/
class Chebot : Prop where
  often (g : GQ) (S : Set GQ) (h : S ∈ 𝓝 g) (n : ℕ) :
    ∃ p : Nat.Primes, n < (p : ℕ) ∧ ∃ τ : GQ, τ * loc p (frob p) * τ⁻¹ ∈ S
