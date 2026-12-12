module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSParam
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact
public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSDefs
public import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeRank
import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix
import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS

open VHS Filter Topology

variable {P : Param}

/-- Minimal part of Leibniz rule we'll need. -/
structure Leibniz (P : Param) {M : Type*} [AddCommGroup M] [Module P.R M]
    (D : M →+ M) : Prop where
  const (a : ℂ) (x : M) :
    D (algebraMap ℂ P.R a • x) = algebraMap ℂ P.R a • D x
  coord (x : M) : D (P.t • x) = P.t • D x + x

section Free

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  [Module P.R M] [Module P.R N]

/-- Over the parameter PID, check absence of torsion at linear factors. -/
theorem free_of_delta [Module.Finite P.R M]
    (h : ∀ z : ℂ, P.Good z → ∀ x : M, P.delta z • x = 0 → x = 0) :
    Module.Free P.R M := by
  -- Cf. Katz.LogConnection.free (without localization)
  let σ := algebraMap (Polynomial ℂ) P.R
  have hp (p : Polynomial ℂ) : p ≠ 0 → ∀ x : M, σ p • x = 0 → x = 0 := by
    induction IsAlgClosed.splits p using Submonoid.closure_induction with
    | mem p hp =>
      rcases hp with (⟨c, rfl⟩ | ⟨z, rfl⟩)
      · intro hc x
        have : c ≠ 0 := fun e => hc (by rw [e]; simp)
        exact (((isUnit_iff_ne_zero.mpr this).map Polynomial.C).map σ).smul_eq_zero.mp
      · intro _ x hx
        have hx' : P.delta (-z) • x = 0 := by
          simpa [← P.poly_X_sub_C] using hx
        by_cases hz : P.Good (-z)
        · exact h _ hz x hx'
        · exact (P.isUnit_delta hz).smul_eq_zero.mp hx'
    | one => simp
    | mul p q _ _ ih jh =>
      intro hpq x hx
      rw [map_mul, mul_smul] at hx
      exact jh (right_ne_zero_of_mul hpq) x (ih (left_ne_zero_of_mul hpq) _ hx)
  rw [Module.free_iff_isTorsionFree, Module.isTorsionFree_iff_smul_eq_zero]
  intro r x hx
  obtain ⟨n, p, e⟩ := IsLocalization.Away.surj P.D r
  by_cases e' : p = 0
  · rw [e', map_zero, mul_eq_zero] at e
    exact Or.inl (e.resolve_right (P.line.d_unit.pow n).ne_zero)
  · refine Or.inr (hp p e' x ?_)
    rw [show σ p = _ from e.symm, mul_comm, mul_smul, hx, smul_zero]

/-- No delta-torsion can persist in a finite module with connection:
otherwise iterated differentiation would produce elements of strictly
increasing torsion exponent. -/
theorem Leibniz.free [Module.Finite P.R M]
    {D : M →+ M} (hD : Leibniz P D) :
    Module.Free P.R M := by
  apply free_of_delta
  intro z _ x hx
  let s := P.delta z
  have h (x : M) : D (s • x) = s • D x + x := by
    unfold s Param.delta
    rw [sub_smul, map_sub, hD.coord, hD.const, sub_smul]
    exact add_sub_right_comm ..
  have hp (n : ℕ) (x : M) :
      D (s ^ (n+1) • x) =
      s ^ (n+1) • D x + ((n : P.R) + 1) • (s ^ n • x) := by
    induction n with
    | zero => simpa using h x
    | succ n ih =>
      rw [pow_succ' s (n+1), mul_smul, h, ih, smul_add, smul_comm s ((n : P.R) + 1),
        mul_smul, ← mul_smul s (s ^ n), ← pow_succ', Nat.cast_succ,
        add_smul ((n : P.R) + 1) 1, one_smul, add_assoc]
  by_contra ne
  have rise (n : ℕ) : ∃ y : M, s ^ (n+1) • y = 0 ∧ s ^ n • y ≠ 0 := by
    induction n with
    | zero => exact ⟨x, by simpa using hx, by simpa using ne⟩
    | succ n ih =>
      obtain ⟨y, ys, yn⟩ := ih
      have e := hp n y
      rw [ys, map_zero, eq_comm, add_eq_zero_iff_eq_neg] at e
      refine ⟨D y, ?_, ?_⟩
      · rw [pow_succ', mul_smul, e, smul_neg, smul_comm s ((n : P.R) + 1), ← mul_smul s (s ^ n),
          ← pow_succ', ys, smul_zero, neg_zero]
      · have u : IsUnit ((n : P.R) + 1) := by
          simpa only [map_add, map_natCast, map_one] using
            (isUnit_iff_ne_zero.mpr (show (n:ℂ)+1 ≠ 0 from Nat.cast_add_one_ne_zero n)).map
              (algebraMap ℂ P.R)
        rwa [e, Ne, neg_eq_zero, u.smul_eq_zero]
  let K (n : ℕ) := LinearMap.ker (LinearMap.lsmul P.R M (s ^ n))
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := wellFounded_gt.has_min (Set.range K) (Set.range_nonempty _)
  apply hn _ ⟨n+1, rfl⟩
  rw [lt_iff_le_not_ge]
  obtain ⟨y, y1, y0⟩ := rise n
  refine ⟨fun x hx => ?_, fun he => y0 (he (show y ∈ K (n+1) from y1))⟩
  change s ^ n • x = 0 at hx
  change s ^ (n+1) • x = 0
  rw [pow_succ', mul_smul, hx, smul_zero]

/-- Given a weaker condition than fiberwise injectivity, a module
mapping into a free module is also free. -/
theorem free_of_divisible_ker [Module.Finite P.R M] [Module.Free P.R N]
    (f : M →ₗ[P.R] N)
    (h : ∀ z : ℂ, P.Good z → ∀ x, f x = 0 → ∃ y, P.delta z • y = x) :
    Module.Free P.R M := by
  apply free_of_delta
  intro z hz x hx
  have inj (n : N) : P.delta z • n = 0 → n = 0 := by
    simpa only [P.delta_ne_zero, false_or] using
      Module.isTorsionFree_iff_smul_eq_zero.mp inferInstance (P.delta z) n
  let K := LinearMap.ker f
  have hk (y : M) (hy : P.delta z • y ∈ K) : y ∈ K := by
    change f _ = 0 at hy
    rw [map_smul] at hy
    exact inj _ hy
  let g := LinearMap.lsmul P.R K (P.delta z)
  have surj : Function.Surjective g := by
    intro t
    obtain ⟨y, e⟩ := h z hz t t.2
    exact ⟨⟨y, hk y (e.symm ▸ t.2)⟩, Subtype.ext e⟩
  let x' : K := ⟨x, hk x (hx.symm ▸ zero_mem K)⟩
  have : x' = 0 :=
    IsNoetherian.injective_of_surjective_endomorphism g surj (by
      rw [map_zero]
      exact Subtype.ext hx)
  exact congrArg Subtype.val this

end Free

/-! ### Moving basis near the origin -/

variable {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Computing the first derivative of a family `e` of bases. It suffices
to know that the coordinates of each constant section are analytic and
satisfy the expected product rule for the derivative of the section. -/
lemma moving_deriv
    (e : ℂ → ι → V) (d : ι → V) (li : LinearIndependent ℂ (e 0))
    (flat : ∀ v : V, ∃ g : ι → ℂ → ℂ,
      (∀ i, AnalyticAt ℂ (g i) 0) ∧
      (∀ᶠ z in 𝓝 0, ∑ i, g i z • e z i = v) ∧
      ∑ i, (g i 0 • d i + deriv (g i) 0 • e 0 i) = 0) :
    ∀ j, AnalyticAt ℂ (fun z => e z j) 0 ∧ HasDerivAt (fun z => e z j) (d j) 0 := by
  classical
  choose g hg he hd using fun j => flat (e 0 j)
  have g0 j i : g j i 0 = if j = i then 1 else 0 :=
    Fintype.linearIndependent_iffₛ.mp li (fun i => g j i 0) (fun i => if j = i then 1 else 0)
      (by rw [(he j).self_of_nhds]; simp) i
  let A : ℂ → Matrix ι ι ℂ := fun z => Matrix.of fun j i => g j i z
  have A0 : A 0 = 1 := Matrix.ext fun j i => (g0 j i).trans (Matrix.one_apply ..).symm
  have ne : (A 0).det ≠ 0 := by simp [A0]
  -- First deduce analyticity of e from the analytic inverse matrix.
  have an (j : ι) : AnalyticAt ℂ (fun z => e z j) 0 := by
    have ha : AnalyticAt ℂ (fun z => ∑ i, (A z)⁻¹ j i • e 0 i) 0 :=
      Finset.analyticAt_fun_sum _ fun i _ =>
        (analyticAt_matrix_inv A hg ne j i).fun_smul analyticAt_const
    refine ha.congr ?_
    filter_upwards [eventually_all.mpr he, (analyticAt_det A hg).continuousAt.eventually_ne ne]
      with z hz det
    have hv (i : ι) : e 0 i = ∑ k, A z i k • e z k := (hz i).symm
    simp_rw [hv, Finset.smul_sum, ← mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply]
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det)]
    simp [Matrix.one_apply]
  intro j
  have hx : HasDerivAt (fun z => ∑ i, g j i z • e z i)
      (∑ i, (g j i 0 • deriv (fun z => e z i) 0 + deriv (g j i) 0 • e 0 i)) 0 :=
    .fun_sum fun i _ =>
      (hg j i).differentiableAt.hasDerivAt.smul (an i).differentiableAt.hasDerivAt
  have hz := hx.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq (he j))
  have eq : deriv (fun z => e z j) 0 = d j := by
    have h := hz.trans (hd j).symm
    simpa [g0, Finset.sum_add_distrib] using h
  exact ⟨an j, eq ▸ (an j).differentiableAt.hasDerivAt⟩

variable {M : Type*} [AddCommGroup M] [Module P.R M]

/-- From expansion of constants in an algebraic basis to period derivative
of all algebraic classes. Here `f z x` is the period vector of the
class x at z, in a fixed marking. -/
theorem section_deriv
    {D : M →+ M} (hD : Leibniz P D)
    (f : ℂ → M → V)
    (e : Module.Basis ι P.R M)
    (bc : ∀ᶠ z in 𝓝 0, IsBC (P.σ z) (f z))
    (flat : ∀ v : V, ∃ g : ι → ℂ → ℂ,
      (∀ i, AnalyticAt ℂ (g i) 0) ∧
      (∀ᶠ z in 𝓝 0, ∑ i, g i z • f z (e i) = v) ∧
      ∑ i, (g i 0 • f 0 (D (e i)) + deriv (g i) 0 • f 0 (e i)) = 0) :
    ∀ x, AnalyticAt ℂ (fun z => f z x) 0 ∧
      HasDerivAt (fun z => f z x) (f 0 (D x)) 0 := by
  have bc0 := bc.self_of_nhds
  have li : LinearIndependent ℂ (fun i => f 0 (e i)) := by
    rw [← funext (bc0.basis_apply e)]
    exact (bc0.basis e).linearIndependent
  have basis := moving_deriv (fun z i => f z (e i)) (fun i => f 0 (D (e i))) li flat
  let Good (x : M) := AnalyticAt ℂ (fun z => f z x) 0 ∧
    HasDerivAt (fun z => f z x) (f 0 (D x)) 0
  have zero : Good 0 := by
    have h : (fun z => f z 0) =ᶠ[𝓝 0] (fun _ => (0 : V)) :=
      bc.mono fun z hz => hz.map_zero
    unfold Good
    rw [map_zero, bc0.map_zero]
    exact ⟨analyticAt_const.congr h.symm, (hasDerivAt_const _ _).congr_of_eventuallyEq h⟩
  have add {x y : M} (hx : Good x) (hy : Good y) : Good (x+y) := by
    have h : (fun z => f z (x+y)) =ᶠ[𝓝 0] (fun z => f z x + f z y) :=
      bc.mono fun z hz => hz.map_add x y
    unfold Good
    rw [map_add, bc0.map_add]
    exact ⟨(hx.1.fun_add hy.1).congr h.symm, (hx.2.add hy.2).congr_of_eventuallyEq h⟩
  have cnst {x : M} (hx : Good x) (c : ℂ) : Good (algebraMap ℂ P.R c • x) := by
    have h : (fun z => f z (algebraMap ℂ P.R c • x)) =ᶠ[𝓝 0] (fun z => c • f z x) := by
      filter_upwards [bc, P.eventually_good] with z hz gz
      rw [hz.map_smul, P.σ_of_good gz, P.ev_const]
    unfold Good
    rw [hD.const, bc0.map_smul, P.σ_of_good P.good_zero, P.ev_const]
    exact ⟨(analyticAt_const.fun_smul hx.1).congr h.symm,
      (hx.2.const_smul c).congr_of_eventuallyEq h⟩
  have tmul (y : M) (hy : AnalyticAt ℂ (fun z => f z y) 0) : Good (P.t • y) := by
    have h : (fun z => f z (P.t • y)) =ᶠ[𝓝 0] (fun z => z • f z y) := by
      filter_upwards [bc, P.eventually_good] with z hz gz
      rw [hz.map_smul, P.σ_of_good gz, P.ev_t]
    refine ⟨(analyticAt_id.fun_smul hy).congr h.symm, ?_⟩
    rw [hD.coord, bc0.map_add, bc0.map_smul, P.σ_of_good P.good_zero, P.ev_t, zero_smul, zero_add]
    apply HasDerivAt.congr_of_eventuallyEq _ h
    simpa using! (hasDerivAt_id (0 : ℂ)).smul hy.differentiableAt.hasDerivAt
  have mul {x : M} (hx : Good x) (r : P.R) : Good (r • x) := by
    -- Write r as c+t*s. For the second term only need analyticity.
    let c := P.ev 0 P.good_zero r
    obtain ⟨s, es⟩ : P.delta 0 ∣ (r - algebraMap ℂ P.R c) :=
      (P.delta_dvd_iff _ P.good_zero _).mpr (by rw [map_sub, P.ev_const, sub_self])
    rw [Param.delta, map_zero, sub_zero, sub_eq_iff_eq_add] at es
    rw [es, add_smul, mul_smul]
    apply add _ (cnst hx c)
    apply tmul
    exact ((P.analyticAt_σ P.good_zero s).fun_smul hx.1).congr
      (bc.mono fun _ h => (h.map_smul s x).symm)
  intro x
  have hx : x ∈ Submodule.span P.R (Set.range e) := by rw [e.span_eq]; trivial
  exact Submodule.span_induction (p := fun x _ => Good x) (s := Set.range e)
    (fun _ ⟨i, eq⟩ => eq ▸ basis i) zero (fun _ _ _ _ => add)
    (fun _ _ _ h => mul h _) hx

/-! ### Criterion for variation

The criterion keeps data for a fiber separate from data on neighboring
fibers: no continuous family of trivializations at the definition level.
Thus users can use any convenient model of each fiber.
-/

/-- Correct image and dimension in degree p. -/
structure Realizes (U : Set M) (d : ℕ) (F : Submodule ℂ V) (f : M → V) : Prop where
  mem (v : V) : v ∈ F ↔ v ∈ f '' U
  rank : Module.finrank ℂ F = d

omit [AddCommGroup M] [Module P.R M] in
/-- Fiber criterion:
the specialization map for the filtered piece is base change,
and its target injects into V with the correct image. -/
theorem Realizes.of_isBC {A B : Type*}
    [AddCommGroup A] [Module P.R A] [Module.Free P.R A]
    [AddCommGroup B] [Module ℂ B]
    (F : Submodule ℂ V) (f : M → V)
    (i : A → M) (j : B →ₗ[ℂ] V)
    {z : ℂ} {hz : P.Good z} {g : A → B}
    (bc : IsBC (P.ev z hz) g)
    (comm : ∀ a, f (i a) = j (g a))
    (inj : Function.Injective j)
    (image : ∀ v, v ∈ F ↔ ∃ b, j b = v) :
    Realizes (Set.range i) (Module.finrank P.R A) F f where
  mem v := by
    rw [image]
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨a, rfl⟩ := bc.surjective (fun c => ⟨_, P.ev_const z hz c⟩) b
      exact ⟨i a, ⟨a, rfl⟩, comm a⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨_, (comm a).symm⟩
  rank := by
    have e : F = LinearMap.range j := SetLike.ext image
    rw [e, LinearMap.finrank_range_of_inj inj, bc.finrank_eq]

/-- Variation criterion. `R z f` says the map f is an allowed specialization to V
at z. We assume such f's exist near zero, and are given one at zero.

`M` represents total-space (relative) de Rham cohomology,
`D` its connection, `e` any basis. `U` is a filtration on M
(no properties needed). `transv` is its algebraic transversality.
`realize` is Hodge flag identification and rank at each fiber.
`flat` says each constant section has an analytic expansion in the basis,
horizontally to first order at zero.

Then the flag family is horizontal at zero; if its derivative vanishes then D
preserves filtration as tested in that fiber. -/
theorem criterion {D : M →+ M} (hD : Leibniz P D)
    (U : ℤ → Set M) (d : ℤ → ℕ)
    (transv : ∀ p, Set.MapsTo D (U p) (U (p-1)))
    (e : Module.Basis ι P.R M)
    (F : ℂ → Fil V)
    (R : ℂ → (M → V) → Prop)
    (near : ∀ᶠ z in 𝓝 0, ∃ f, R z f)
    {f₀ : M → V} (cen : R 0 f₀)
    (bc : ∀ z f, R z f → IsBC (P.σ z) f)
    (realize : ∀ z f, R z f → ∀ p, Realizes (U p) (d p) (F z p) f)
    (flat : ∀ v : V, ∃ g : ι → ℂ → ℂ,
      (∀ i, AnalyticAt ℂ (g i) 0) ∧
      (∀ᶠ z in 𝓝 0, ∀ f, R z f → ∑ i, g i z • f (e i) = v) ∧
      ∑ i, (g i 0 • f₀ (D (e i)) + deriv (g i) 0 • f₀ (e i)) = 0) :
    Horizontal F 0 ∧ (1 ∈ invisible F 0 → ∀ p, ∀ x ∈ U p, f₀ (D x) ∈ F 0 p) := by
  classical
  -- Make a total choice; this is not an additional variation hypothesis.
  obtain ⟨f, e0, hf⟩ :
      ∃ f : ℂ → M → V, f 0 = f₀ ∧ ∀ᶠ z in 𝓝 0, R z (f z) := by
    refine ⟨fun z => if z = 0 then f₀ else if h : ∃ f, R z f then h.choose else f₀,
      ite_eq_left rfl, ?_⟩
    filter_upwards [near] with z hz
    by_cases hz0 : z = 0
    · rwa [ite_eq_left hz0, hz0]
    · rw [ite_eq_right hz0, dite_eq_left hz]; exact hz.choose_spec
  have der : ∀ x, AnalyticAt ℂ (fun z => f z x) 0 ∧
      HasDerivAt (fun z => f z x) (f 0 (D x)) 0 := by
    refine section_deriv hD f e (hf.mono fun z h => bc _ _ h) fun v => ?_
    obtain ⟨g, ha, hp, hd⟩ := flat v
    exact ⟨g, ha, (hp.and hf).mono (fun z h => h.1 _ h.2), by rwa [e0]⟩
  have sec {p : ℤ} {x : M} (hx : x ∈ U p) :
      VHS.IsSection F 0 p (fun z => f z x) :=
    ⟨(der x).1, hf.mono fun z hz => ((realize z _ hz p).mem _).mpr ⟨x, hx, rfl⟩⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p
    filter_upwards [hf] with z hz
    rw [(realize _ _ hz p).rank, (realize _ _ cen p).rank]
  · intro p v hv
    obtain ⟨x, hx, rfl⟩ := ((realize _ _ cen p).mem v).mp hv
    refine ⟨fun z => f z x, sec hx, congrFun e0 x, fun a => ?_⟩
    rw [← toSpanSingleton_deriv, (der x).2.deriv, e0]
    exact (F 0 _).smul_mem a
      (((realize _ _ cen _).mem _).mpr ⟨_, transv p hx, rfl⟩)
  · intro inv p x hx
    have h := inv p _ (sec hx)
    rwa [fderiv_apply_one_eq_deriv, (der x).2.deriv, e0] at h

end OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS
