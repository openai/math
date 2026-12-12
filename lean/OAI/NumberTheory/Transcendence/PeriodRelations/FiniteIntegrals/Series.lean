module

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Mixed Tate algebra

Convergent monoid series, for finite-place integrals. Exponents can be
mixed (natural and signed); neither multivariate power series nor Hahn
nor the Laurent localization of restricted series would do as-is.
We build the underlying c₀ module first, then multiply by continuous
extension of multiplying monomials (idea as in Shared.TateAlgebra.Basic).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteIntegrals

open Filter Topology Function

/-- Series with coefficients tending to zero off finite sets. -/
@[ext]
structure Series (M K : Type) [NontriviallyNormedField K] where
  coeff : M → K
  tendsto : Tendsto coeff cofinite (𝓝 0)

namespace Series

variable {M K : Type} [NontriviallyNormedField K]

def equiv : letI : TopologicalSpace M := ⊥; Series M K ≃ ZeroAtInftyContinuousMap M K :=
  letI : TopologicalSpace M := ⊥
  letI : DiscreteTopology M := ⟨rfl⟩
  { toFun := fun f => ⟨⟨f.coeff, continuous_of_discreteTopology⟩, by
      rw [cocompact_eq_cofinite]
      exact f.tendsto⟩
    invFun := fun f => ⟨f, (cocompact_eq_cofinite M) ▸ f.zero_at_infty'⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

instance : NormedAddCommGroup (Series M K) :=
  letI : TopologicalSpace M := ⊥
  equiv.normedAddCommGroup

instance : NormedSpace K (Series M K) :=
  letI : TopologicalSpace M := ⊥
  let e := (equiv (M := M) (K := K)).addEquiv
  letI := e.module K
  { norm_smul_le := fun a f => norm_smul_le a (equiv f) }

instance [CompleteSpace K] : CompleteSpace (Series M K) := by
  let : TopologicalSpace M := ⊥
  let e : Series M K ≃ᵢ ZeroAtInftyContinuousMap M K := ⟨equiv, fun _ _ => rfl⟩
  exact e.completeSpace

lemma norm_coeff_le (f : Series M K) (m : M) : ‖f.coeff m‖ ≤ ‖f‖ :=
  letI : TopologicalSpace M := ⊥
  (equiv f).toBCF.norm_coe_le_norm m

lemma norm_le {f : Series M K} {c : ℝ} (hc : 0 ≤ c) :
    ‖f‖ ≤ c ↔ ∀ m, ‖f.coeff m‖ ≤ c := by
  let : TopologicalSpace M := ⊥
  exact BoundedContinuousFunction.norm_le (f := (equiv f).toBCF) hc

variable (f g : Series M K) (m : M)

@[simp] lemma coeff_zero : (0 : Series M K).coeff m = 0 := rfl
@[simp] lemma coeff_add : (f + g).coeff m = f.coeff m + g.coeff m := rfl
@[simp] lemma coeff_sub : (f - g).coeff m = f.coeff m - g.coeff m := rfl
@[simp] lemma coeff_neg : (-f).coeff m = - f.coeff m := rfl
lemma coeff_smul (a : K) : (a • f).coeff m = a * f.coeff m := rfl

def coeffL (m : M) : Series M K →L[K] K :=
  LinearMap.mkContinuous
    { toFun := fun f => f.coeff m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun f => by rw [one_mul]; exact norm_coeff_le f m)

@[simp] lemma coeffL_apply : coeffL m f = f.coeff m := rfl

@[fun_prop]
lemma continuous_coeff : Continuous fun f : Series M K => f.coeff m :=
  (coeffL m).continuous

instance [IsUltrametricDist K] : IsUltrametricDist (Series M K) := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro f g
  refine (norm_le (by positivity)).mpr fun x => ?_
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le_max (norm_coeff_le f x) (norm_coeff_le g x))

/-- A single monomial (with unit coefficient). -/
def mon (m : M) : Series M K := by
  classical
  refine ⟨fun x => if m = x then 1 else 0, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_cofinite_ne m] with x h
  rw [ite_eq_right h.symm]

@[simp] lemma coeff_mon [DecidableEq M] (x : M) :
    (mon m : Series M K).coeff x = if m = x then 1 else 0 := by
  simp [mon]

@[simp] lemma norm_mon : ‖(mon m : Series M K)‖ = 1 := by
  classical
  apply le_antisymm
  · simp_rw [norm_le zero_le_one, coeff_mon]
    intro x
    split <;> simp
  · simpa using norm_coeff_le (mon m : Series M K) m

section Lift
variable {A : Type} [NormedAddCommGroup A] [NormedSpace K A]
  [IsUltrametricDist A] [CompleteSpace A]

variable {v : M → A} (h : ∀ x, ‖v x‖ ≤ 1)
include h

lemma summable_smul : Summable (fun x => f.coeff x • v x) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  apply squeeze_zero_norm (a := fun x => ‖f.coeff x‖) _ (by simpa using f.tendsto.norm)
  exact fun x => (norm_smul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (h x))

omit [CompleteSpace A] in
lemma tsum_smul_le : ‖∑' x, f.coeff x • v x‖ ≤ ‖f‖ := by
  cases isEmpty_or_nonempty M
  · simp
  exact IsUltrametricDist.norm_tsum_le_of_forall_le fun x =>
    (norm_smul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (h x)).trans
      (norm_coeff_le f x))

-- c.f. TateAlgebra.T.liftData
opaque liftData :
    {L : Series M K →L[K] A // ∀ f, L f = ∑' x, f.coeff x • v x} :=
  ⟨LinearMap.mkContinuous
    { toFun := fun f => ∑' x, f.coeff x • v x
      map_add' := fun f g => by
        simp only [coeff_add, add_smul]
        exact (summable_smul f h).tsum_add (summable_smul g h)
      map_smul' := fun a f => by
        simp only [coeff_smul, mul_smul, RingHom.id_apply]
        exact ((summable_smul f h).hasSum.const_smul a).tsum_eq }
    1 (fun f => by rw [one_mul]; exact tsum_smul_le f h),
   fun _ => rfl⟩

def lift : Series M K →L[K] A := (liftData h).val

lemma lift_apply :
    lift h f = ∑' x, f.coeff x • v x :=
  (liftData h).property _

lemma norm_lift_le : ‖lift h f‖ ≤ ‖f‖ := by
  rw [lift_apply]
  exact tsum_smul_le f h

lemma opNorm_lift_le : ‖lift (K := K) h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]
    exact norm_lift_le f h

@[simp] lemma lift_mon : lift (K := K) h (mon m) = v m := by
  classical
  simp [lift_apply, ite_smul]

end Lift

variable [IsUltrametricDist K] [CompleteSpace K]

lemma hasSum : HasSum (fun x => f.coeff x • mon x) f := by
  classical
  have s := (summable_smul (v := mon (K := K)) f (fun x => (norm_mon x).le)).hasSum
  convert s using 1
  ext x
  simpa [coeff_smul] using ((coeffL x).hasSum s).tsum_eq

@[elab_as_elim]
lemma induction {P : Series M K → Prop} (f : Series M K)
    (closed : IsClosed {x | P x}) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (smul_mon : ∀ (a : K) (m : M), P (a • mon m)) : P f :=
  closed.mem_of_tendsto f.hasSum (.of_forall fun _ =>
    Finset.sum_induction _ P add zero fun _ _ => smul_mon ..)

lemma clm_ext {A : Type} [NormedAddCommGroup A] [NormedSpace K A]
    (L R : Series M K →L[K] A) (h : ∀ m, L (mon m) = R (mon m)) : L = R := by
  ext f
  induction f using induction with
  | closed => exact isClosed_eq L.continuous R.continuous
  | zero => simp
  | add _ _ x y => rw [map_add, map_add, x, y]
  | smul_mon => rw [map_smul, map_smul, h]

variable [AddCommMonoid M]

def shift (m : M) : Series M K →L[K] Series M K :=
  lift (v := fun x => mon (m + x)) fun _ => (norm_mon _).le

local instance clmUltra {𝕜 E F : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [IsUltrametricDist F] :
    IsUltrametricDist (E →L[𝕜] F) := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro L R
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
    ((L.le_opNorm x).trans (by gcongr; apply le_max_left))
    ((R.le_opNorm x).trans (by gcongr; apply le_max_right)))

def mul : Series M K →L[K] Series M K →L[K] Series M K :=
  lift (v := shift) fun _ => opNorm_lift_le _

instance : Mul (Series M K) := ⟨fun f g => mul f g⟩

instance : One (Series M K) := ⟨mon 0⟩

lemma mul_apply : mul f g = f * g := rfl

@[simp] lemma mon_mul_mon (n) :
    mon m * mon n = (mon (m+n) : Series M K) := by
  erw [← mul_apply, mul, lift_mon, shift, lift_mon]

lemma comm : f * g = g * f := by
  suffices h : mul (M := M) (K := K) = mul.flip from
    congr($(h) f g)
  refine clm_ext _ _ fun a => clm_ext _ _ fun b => ?_
  simp [mul_apply, add_comm]

lemma one : 1 * f = f := by
  suffices h : mul (1 : Series M K) = .id K _ from congr($(h) f)
  refine clm_ext _ _ fun a => ?_
  change (mon 0 : Series M K) * mon a = mon a
  simp

omit [AddCommMonoid M] in
lemma clm_ext_at {A : Type} [NormedAddCommGroup A] [NormedSpace K A]
    (L R : Series M K →L[K] A) (f : Series M K)
    (h : ∀ m, L (mon m) = R (mon m)) : L f = R f := by rw [clm_ext L R h]

lemma assoc (h) : f * g * h = f * (g * h) := by
  refine clm_ext_at ((mul.flip h).comp (mul.flip g)) (mul.flip (g * h)) f fun a => ?_
  refine clm_ext_at ((mul.flip h).comp (mul (mon a)))
    ((mul (mon a)).comp (mul.flip h)) g fun b => ?_
  refine clm_ext_at (mul (mon a * mon b)) ((mul (mon a)).comp (mul (mon b))) h fun c => ?_
  change (mon a : Series M K) * mon b * mon c = mon a * (mon b * mon c)
  simp [add_assoc]

instance : NormedCommRing (Series M K) where
  __ := (inferInstance : NormedAddCommGroup (Series M K))
  mul_comm f g := comm f g
  mul_assoc f g h := assoc f g h
  one_mul f := one f
  mul_one f := (comm f 1).trans (one f)
  left_distrib f := map_add (mul f)
  right_distrib f g h := map_add (mul.flip h) f g
  mul_zero f := map_zero (mul f)
  zero_mul f := map_zero (mul.flip f)
  norm_mul_le f g := ((mul f).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right (norm_lift_le f _) (norm_nonneg _))

instance : NormOneClass (Series M K) := ⟨norm_mon 0⟩

instance : NormedAlgebra K (Series M K) where
  __ := Algebra.ofModule
    (fun a f g => map_smul (mul.flip g) a f)
    (fun a f g => map_smul (mul f) a g)
  norm_smul_le := norm_smul_le

omit [IsUltrametricDist K] [CompleteSpace K] in
@[simp] lemma mon_zero : (mon 0 : Series M K) = 1 := rfl

lemma coeff_hassum {ι : Type} {u : ι → Series M K} (h : HasSum u f) :
    HasSum (fun i => (u i).coeff m) (f.coeff m) :=
  (coeffL m).hasSum h

lemma hasSum_mul : HasSum (fun x => f.coeff x • (mon x * g)) (f * g) := by
  simpa only [smul_mul_assoc] using f.hasSum.mul_right g

/-- Convolution (as an iterated sum). -/
lemma coeff_mul [DecidableEq M] :
    (f * g).coeff m =
      ∑' i, f.coeff i * ∑' j, if i + j = m then g.coeff j else 0 := by
  rw [← (coeff_hassum _ m (hasSum_mul f g)).tsum_eq]
  apply tsum_congr
  intro i
  rw [coeff_smul, mul_comm (mon i) g,
    ← (coeff_hassum _ m (hasSum_mul g (mon i))).tsum_eq]
  simp [coeff_smul, add_comm]

variable {R : Type} [CommSemiring R] (σ : R →+* K)

/-- Include monoid polynomials. -/
def poly : AddMonoidAlgebra R M →+* Series M K :=
  AddMonoidAlgebra.liftNCRingHom ((algebraMap K _).comp σ)
    { toFun := fun m => mon m.toAdd
      map_one' := rfl
      map_mul' := fun _ _ => (mon_mul_mon ..).symm }
    fun _ _ => .all ..

lemma poly_single (m : M) (r) :
    poly σ (AddMonoidAlgebra.single m r) = σ r • (mon m : Series M K) := by
  simp [poly, Algebra.smul_def]

lemma coeff_poly (u : AddMonoidAlgebra R M) (m) :
    (poly σ u).coeff m = σ (u.coeff m) := by
  classical
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simp [a, b]
  | single =>
    simp [poly_single, coeff_smul, apply_ite σ, Finsupp.single_apply]

lemma poly_injective (hσ : Injective σ) :
    Injective (poly (M := M) σ) := by
  intro u v h
  ext m
  apply hσ
  rw [← coeff_poly, ← coeff_poly, h]

lemma convolution [DecidableEq M] :
    HasSum (fun i : M × M => if i.1 + i.2 = m then f.coeff i.1 * g.coeff i.2 else 0)
      ((f*g).coeff m) := by
  have : NonarchimedeanRing (Series M K) := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  simpa [↓reduceIte, smul_mul_smul_comm, coeff_smul, mul_comm] using
    coeff_hassum _ m (f.hasSum.mul_of_nonarchimedean g.hasSum)

lemma norm_hasSum_lt {ι A : Type} [NormedAddCommGroup A] [IsUltrametricDist A]
    {x : A} {v : ι → A} (h : HasSum v x) {c : ℝ} (c0 : 0 < c)
    (hv : ∀ i, ‖v i‖ < c) : ‖x‖ < c := by
  rw [← mem_ball_zero_iff]
  refine (IsUltrametricDist.isClosed_ball ..).mem_of_tendsto h (.of_forall fun s => ?_)
  rw [mem_ball_zero_iff]
  exact Finset.sum_induction _ (fun y => ‖y‖ < c)
    (fun _ _ a b => (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt a b))
    (by simpa) (fun i _ => hv i)

lemma norm_hasSum_ge {ι A : Type} [NormedAddCommGroup A] [IsUltrametricDist A]
    {x : A} {v : ι → A} (h : HasSum v x) {c : ℝ} {a : ι} (ha : c ≤ ‖v a‖)
    (hv : ∀ i, i ≠ a → ‖v i‖ < c) : c ≤ ‖x‖ := by
  classical
  by_contra! hn
  have h0 := (norm_nonneg x).trans_lt hn
  have hlt := norm_hasSum_lt ((hasSum_ite_eq a (v a)).sub h) h0 (fun i => by
    by_cases e : i = a
    · simpa [e]
    · simpa [e] using hv i e)
  exact ha.not_gt (by
    rw [← sub_add_cancel (v a) x]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hlt hn))

lemma norm_lt {f : Series M K} {c : ℝ} (hc : 0 < c) :
    ‖f‖ < c ↔ ∀ m, ‖f.coeff m‖ < c :=
  ⟨fun h m => (f.norm_coeff_le m).trans_lt h,
   fun h => norm_hasSum_lt f.hasSum hc fun m => by simpa [norm_smul] using h m⟩

lemma peaks (hf : f ≠ 0) :
    ∃ s : Finset M, s.Nonempty ∧ ∀ m, m ∈ s ↔ ‖f.coeff m‖ = ‖f‖ := by
  have h := Metric.tendsto_nhds.mp f.tendsto ‖f‖ (norm_pos_iff.mpr hf)
  simp_rw [dist_zero_right, lt_iff_le_and_ne, norm_coeff_le, true_and] at h
  rw [eventually_cofinite] at h
  simp only [not_not, ne_eq] at h
  refine ⟨h.toFinset, ?_, by simp⟩
  simp only [Set.Finite.toFinset_nonempty]
  by_contra! hn
  exact lt_irrefl ‖f‖ ((norm_lt (norm_pos_iff.mpr hf)).mpr fun m =>
    (f.norm_coeff_le m).lt_of_ne (by simpa using (Set.ext_iff.mp hn m)))

lemma exists_peak : ∃ m, ‖f.coeff m‖ = ‖f‖ := by
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf]⟩
  obtain ⟨_, ⟨m, hm⟩, h⟩ := f.peaks hf
  exact ⟨m, (h _).mp hm⟩

instance [UniqueSums M] : NormMulClass (Series M K) where
  norm_mul f g := by
    classical
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    have hfp := norm_pos_iff.mpr hf
    have hgp := norm_pos_iff.mpr hg
    obtain ⟨_, fs, fh⟩ := f.peaks hf
    obtain ⟨_, gs, gh⟩ := g.peaks hg
    obtain ⟨a, ha, b, hb, u⟩ := UniqueSums.uniqueAdd_of_nonempty fs gs
    refine (norm_mul_le ..).antisymm (le_trans ?_ (norm_coeff_le _ (a+b)))
    refine norm_hasSum_ge (a := (a, b)) (convolution f g _) ?_ ?_
    · simp [(fh _).mp ha, (gh _).mp hb]
    rintro ⟨i,j⟩ h
    by_cases e : i + j = a + b
    · simp only [e, ite_true, norm_mul]
      rcases (f.norm_coeff_le i).eq_or_lt with ei|hlt
      · rcases (g.norm_coeff_le j).eq_or_lt with ej|hlt
        · exact (h (Prod.mk.injEq .. |>.mpr (u ((fh _).mpr ei) ((gh _).mpr ej) e))).elim
        rw [ei]
        gcongr
      · exact (mul_le_mul_of_nonneg_left (g.norm_coeff_le j) (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_right hlt hgp)
    · simpa [e] using mul_pos hfp hgp

instance : Nontrivial (Series M K) :=
  ⟨1, 0, fun e => by simpa using congrArg norm e⟩

instance [UniqueSums M] : IsDomain (Series M K) :=
  NoZeroDivisors.to_isDomain _

end Series

end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteIntegrals
