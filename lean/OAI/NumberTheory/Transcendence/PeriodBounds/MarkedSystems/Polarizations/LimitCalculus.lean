module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.LimitFiltration
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Dual
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tens
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedOrbitGrowth
import OAI.NumberTheory.Transcendence.IteratedPeriods.FlagLimits
import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskGaugeLimits
import OAI.NumberTheory.Transcendence.IteratedPeriods.MonodromyLogarithm
import OAI.NumberTheory.Transcendence.IteratedPeriods.BoundaryDuality
import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Dilation

/-!
# Limit calculus

Morphisms, tensor, dual, and reparameterization on limiting MHS,
for *Arithmetic estimates* Proposition 8.2.

 In particular this uses:

* OAI.NumberTheory.Transcendence.MumfordTate.Spec monodromy weight filtration.
* `IsPolarizedPeriodDisk` and `ConvergesByGauges` for iterated periods, including intertwinings (`pw` as in MonLog)
  and flag convergence.
  Here the same tools work for comparing different index types.
* IteratedPeriods: tensor analysis using nilpotent orbits.
* Inherit duality.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Limit

open Groups Matrix Filter OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy
open NormedSpace (exp)
open scoped Matrix.Norms.Operator _root_.Topology Kronecker

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable {w w' : ℤ} {T : Mat m} {U : Mat n} {f : ℂ → Filtration m} {g : ℂ → Filtration n}
  {M : MHS m} {N : MHS n}

/-! ## Intertwining -/

lemma mw_map {L : Matrix n m ℂ} (h : L * T = U * L) (a : ℤ) :
    (mw T a).map L.mulVecLin ≤ mw U a := by
  have pw j : L * T^j = U^j * L := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_succ]; exact msq_mul ih h
  apply Submodule.map_le_iff_le_comap.mpr
  refine mw_le.mpr ?_
  intro j k jk x hx
  change L *ᵥ _ ∈ mw U a
  rw [mulVec_mulVec, pw, ← mulVec_mulVec]
  apply mem_mw jk
  rw [mulVec_mulVec x, ← pw, ← mulVec_mulVec, mulVec_mulVec (_ *ᵥ x), ← pw,
    ← mulVec_mulVec, hx, mulVec_zero]

local instance : (comap Complex.im atTop).NeBot := by
  simp [comap_neBot_iff_compl_range, Complex.im_surjective.range_eq]

lemma cover_one (h : IsNilpotent (T - 1)) : IsUnipotentCover T 1 :=
  ⟨one_pos, by simpa⟩

public lemma isHom {L : Matrix n m ℂ} (h : Limit w T f M) (k : Limit w U g N)
    (rat : IsRationalPoint ℚ L)
    (mono : L * T = U * L)
    (flag : ∀ᶠ z in comap Complex.im atTop, ∀ p, (f z p).map L.mulVecLin ≤ g z p) :
    M.IsHom N L := by
  have c := logarithm_intertwine (cover_one h.unip).quasi (cover_one k.unip).quasi mono
  refine ⟨rat, fun j => ?_, fun p => ?_⟩
  · rw [h.weight, k.weight]
    exact mw_map c _
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, tv, ev⟩ := (h.extend.convergesByGauges one_pos).exists_vector_tendsto hx
    refine (k.extend.convergesByGauges one_pos).mem_of_tendsto
      (L.mulVecLin.continuous_of_finiteDimensional.continuousAt.tendsto.comp tv) ?_
    filter_upwards [ev, flag] with z ez fg
    obtain ⟨y, hy, ey⟩ := ez
    refine ⟨L *ᵥ y, fg p ⟨y, hy, rfl⟩, ?_⟩
    change exp _ *ᵥ L *ᵥ y = L *ᵥ v z
    change exp _ *ᵥ y = _ at ey
    have d : (-z • logarithm U) * L = L * (-z • logarithm T) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, c]
    rw [mulVec_mulVec, OAI.NumberTheory.Transcendence.Schanuel.Interpolation.through_exp d, ← mulVec_mulVec, ey]

/-! ## Logarithmic reparameterization -/

public lemma reparam {g : ℂ → Filtration m} {N : MHS m}
    (h : Limit w T f M) (k : Limit w T g N)
    {r : ℂ → ℂ} {c : ℂ}
    (cr : Tendsto (fun z => r z - z) (comap Complex.im atTop) (𝓝 c))
    (tr : Tendsto r (comap Complex.im atTop) (comap Complex.im atTop))
    (e : ∀ᶠ z in comap Complex.im atTop, f (r z) = g z) :
    N.W = M.W ∧ N.F = push (exp (c • logarithm T)) M.F := by
  refine ⟨funext fun j => by rw [h.weight, k.weight], ?_⟩
  refine (k.extend.convergesByGauges one_pos).unique ?_
  obtain ⟨a, ta, fa⟩ := (h.extend.convergesByGauges one_pos).comp tr
  have s : Continuous (fun z : ℂ => exp (z • logarithm T)) := by fun_prop
  have u := Matrix.isUnit_exp (c • logarithm T)
  refine ⟨fun z => exp ((r z - z) • logarithm T) * a z * (exp (c • logarithm T))⁻¹, ?_, ?_⟩
  · simpa [mat_mul_inv u] using
      ((s.continuousAt.tendsto.comp cr).mul ta).mul_const (exp (c • logarithm T))⁻¹
  · filter_upwards [fa, e] with z hz ez
    rw [← push_mul, mul_assoc, mat_inv_mul u, mul_one, push_mul, ← hz, ez,
      ← push_mul, ← Matrix.exp_add_of_commute, ← add_smul]
    · rw [show r z - z + -r z = -z by abel]
    · exact ((Commute.refl _).smul_left _).smul_right _

/-! ## Tensor -/

-- Similar short argument in OAI.NumberTheory.Transcendence.MixedTate.AV.X.MatchCore for systems.
lemma eq_mhs {P : MHS m} (wt : M.W ≤ P.W) (fg : M.F ≤ P.F) : M = P := by
  have h : M.IsHom P 1 :=
    ⟨M.sys.isHom_id.rat, fun j => by simpa using wt j, fun j => by simpa using fg j⟩
  refine MHS.action_injective (MonoidHom.ext fun t => Units.ext ?_)
  simpa using h.comm t

open OAI.NumberTheory.Transcendence.IteratedPeriods

lemma ray (vertical : PeriodDiskLimitTheory) {B : Pairing m} {r : ℝ}
    (v : IsPolarizedPeriodDisk B w T r f) (h : Limit w T f M) :
    PolarizedOrbit B (logarithm T) M.F := by
  obtain ⟨l⟩ := vertical v
  have ef : M.F = l.F f := (h.extend.convergesByGauges one_pos).unique (l.convergesByGauges v)
  rw [ef]
  refine ⟨logarithm_nil T, l.skew, l.lowers v, ?_⟩
  filter_upwards [eventually_gt_atTop (r + l.C)] with y hy
  exact (l.pure v (Complex.I * y) (by simpa using hy)).1

lemma tensor_log_exp (h : IsNilpotent (T - 1)) (k : IsNilpotent (U - 1)) :
    exp (kroneckerSum (logarithm T) (logarithm U)) = T ⊗ₖ U := by
  have e := (cover_one h).exp_logarithm
  have e' := (cover_one k).exp_logarithm
  simp only [Nat.cast_one, one_smul, pow_one] at e e'
  rw [exp_kroneckerSum, e, e']

public lemma tensor_unip (h : IsNilpotent (T - 1)) (k : IsNilpotent (U - 1)) :
    IsNilpotent ((T ⊗ₖ U) - 1) := by
  rw [← tensor_log_exp h k]
  exact exp_unip (isNilpotent_kroneckerSum (logarithm_nil _) (logarithm_nil _))

public lemma tensor_eq (vertical : PeriodDiskLimitTheory)
    {B : Pairing m} {C : Pairing n} {r s : ℝ}
    (v : IsPolarizedPeriodDisk B w T r f) (v' : IsPolarizedPeriodDisk C w' U s g)
    (h : Limit w T f M) (k : Limit w' U g N) {P : MHS (m × n)}
    (t : Limit (w + w') (T ⊗ₖ U) (fun z => convSub vecTensor (f z) (g z)) P) :
    M.tens N = P := by
  have log : logarithm (T ⊗ₖ U) = kroneckerSum (logarithm T) (logarithm U) := by
    simpa using (eq_smul_logarithm (T := T ⊗ₖ U) (d := 1) one_pos
      (isNilpotent_kroneckerSum (logarithm_nil T) (logarithm_nil U)) (by rw [pow_one, tensor_log_exp h.unip k.unip])).symm
  apply eq_mhs
  · intro j
    change convSub vecTensor M.W N.W j ≤ _
    apply convSub_le
    rintro a b rfl
    rw [h.weight, k.weight, t.weight, log, add_sub_add_comm]
    exact Submodule.map₂_le.mpr fun x hx y hy =>
      (h.ray vertical v).vecTensor_mem_monodromyWeight (k.ray vertical v') _ _ _ _ hx hy
  · have c := t.extend.convergesByGauges one_pos
    obtain ⟨a, ta, fa⟩ := h.extend.convergesByGauges one_pos
    obtain ⟨b, tb, fb⟩ := k.extend.convergesByGauges one_pos
    refine le_of_eq (c.unique ?_).symm
    refine ⟨fun z => a z ⊗ₖ b z, ?_, ?_⟩
    · rw [← one_kronecker_one (m := m) (n := n)]
      have c : Continuous (fun p : Mat m × Mat n => p.1 ⊗ₖ p.2) :=
        continuous_matrix fun _ _ =>
          (continuous_fst.matrix_elem ..).mul (continuous_snd.matrix_elem ..)
      exact c.continuousAt.tendsto.comp (ta.prodMk_nhds tb)
    · filter_upwards [fa, fb] with z ha hb
      have e : -z • kroneckerSum (logarithm T) (logarithm U) =
          kroneckerSum (-z • logarithm T) (-z • logarithm U) := by
        rw [kroneckerSum, kroneckerSum, smul_add, smul_kronecker, kronecker_smul]
      change push _ (tensorFiltration _ _) = push _ (tensorFiltration _ _)
      rw [log, e, exp_kroneckerSum, push_tensorFiltration, ha, hb, push_tensorFiltration]

/-! ## Dual -/

lemma pair_nil {x y : m → ℂ} {r s : ℕ} (h : T ^ r *ᵥ x = 0) (e : r ≤ s) :
    x ⬝ᵥ (-Tᵀ) ^ s *ᵥ y = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_pow, transpose_neg, transpose_transpose,
    show -T = (-1 : ℂ) • T by simp, smul_pow, smul_mulVec]
  rw [show s = s - r + r by omega, pow_add T, ← mulVec_mulVec, h, mulVec_zero, smul_zero,
    zero_dotProduct]

lemma mw_dual {i j : ℤ} (h : i + j < 0) : mw (-Tᵀ) i ≤ dotPerp (mw T j) := by
  refine mw_le.mpr ?_
  intro a b ab x hx
  apply mem_dotPerp.mpr
  change mw T j ≤ LinearMap.ker (dotProductEquiv ℂ m ((-Tᵀ)^a *ᵥ x))
  refine mw_le.mpr ?_
  intro c d cd y hy
  change (-Tᵀ)^a *ᵥ x ⬝ᵥ T^c *ᵥ y = 0
  by_cases r : d + 1 ≤ a
  · exact (dotProduct_comm ..).trans (pair_nil hy r)
  · have t := pair_nil (y := y) hx (show b + 1 ≤ c by omega)
    simpa using t

public lemma dual_unip {A : GL m ℂ} (h : IsNilpotent (A.val - 1)) :
    IsNilpotent ((glDual A).val - 1) := by
  simpa using ((isUnipotentCover_dual _ _).mpr (cover_one h)).2

public lemma dual_eq {A : GL m ℂ} {P : MHS m}
    (h : Limit w A.val f M)
    (k : Limit (-w) (glDual A).val (fun z p => dotPerp (f z (1-p))) P) :
    M.dual = P := by
  have log := logarithm_dual (cover_one h.unip).quasi
  symm
  apply eq_mhs
  · intro j
    change P.W j ≤ dotPerp (M.W (-1-j))
    rw [k.weight, h.weight, log]
    exact mw_dual (by omega)
  · have d := k.extend
    rw [log] at d
    exact ((d.convergesByGauges one_pos).unique ((h.extend.dual one_pos).convergesByGauges one_pos)).le

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Limit
