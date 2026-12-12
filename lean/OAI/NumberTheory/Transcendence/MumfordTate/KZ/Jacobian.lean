module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Polynomial Jacobian

Elementary analytic bridge and implicit functions for polynomial systems.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyImplicit

open Set Filter Topology


open MvPolynomial
open scoped ContDiff

variable {R K : Type*} [CommSemiring R] [NontriviallyNormedField K] [Algebra R K]
variable {ι : Type*}

lemma hasDerivAt_aeval_update [DecidableEq ι] (p : MvPolynomial ι R)
    (x : ι → K) (i : ι) :
    HasDerivAt (fun y => aeval (Function.update x i y) p)
      (aeval x (pderiv i p)) (x i) := by
  induction p using MvPolynomial.induction_on with
  | C => simpa using hasDerivAt_const _ _
  | add p q hp hq => simpa using! hp.add hq
  | mul_X p j hp =>
    rw [pderiv_mul]
    rcases eq_or_ne j i with rfl|h
    · simpa using! hp.mul (hasDerivAt_id' _)
    · simpa [h] using hp.mul_const (x j)

variable [Fintype ι]

lemma contDiff_aeval {n : ℕ∞ω} (p : MvPolynomial ι R) :
    ContDiff K n (fun x : ι → K => aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp [contDiff_const]
  | add p q hp hq => simpa using hp.add hq
  | mul_X p j hp => simpa using hp.mul (contDiff_apply K K j)

lemma fderiv_aeval_single [DecidableEq ι] (p : MvPolynomial ι R) (x : ι → K) (i : ι) :
    fderiv K (fun y => aeval y p) x (Pi.single i 1) = aeval x (pderiv i p) := by
  have h := ((contDiff_aeval (n := 1) p).differentiable (by simp) x).hasFDerivAt
  have he := h
  nth_rw 2 [← Function.update_eq_self i x] at he
  exact (he.comp_hasDerivAt _ (hasDerivAt_update x i _)).unique
    (hasDerivAt_aeval_update p x i)

lemma matrix_fderiv_aeval [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : κ → MvPolynomial ι R) (x : ι → K) :
    LinearMap.toMatrix' (fderiv K (fun y i => aeval y (p i)) x).toLinearMap =
      Matrix.of fun i j => aeval x (pderiv j (p i)) := by
  rw [fderiv_pi (fun i => (contDiff_aeval (n := 1) (p i)).differentiable (by simp) x)]
  ext i j
  rw [LinearMap.toMatrix'_apply]
  exact fderiv_aeval_single _ _ _

/-- At a nonsingular point, the polynomial map is locally invertible analytically. -/
lemma exists_inverse [DecidableEq ι] [CompleteSpace K]
    (p : ι → MvPolynomial ι R) (x : ι → K)
    (hj : (Matrix.of fun i j => aeval x (pderiv j (p i))).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ι → K) (ι → K),
      (⇑e = fun y i => aeval y (p i)) ∧ x ∈ e.source ∧
      ContDiffAt K ω e.symm (e x) := by
  let f := fun y : ι → K => fun i => aeval y (p i)
  have hf : ContDiff K ω f := contDiff_pi.mpr fun i => contDiff_aeval _
  rw [← matrix_fderiv_aeval, LinearMap.det_toMatrix'] at hj
  let L := (LinearMap.equivOfDetNeZero _ hj).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt f L.toContinuousLinearMap x :=
    (hf.analyticOnNhd x (mem_univ _)).hasStrictFDerivAt
  let e := hd.toOpenPartialHomeomorph f
  have hx : x ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨e, rfl, hx, e.contDiffAt_symm (f₀':=L) (e.map_source hx) ?_ ?_⟩
  · rw [e.left_inv hx]
    exact hd.hasFDerivAt
  · exact hf.contDiffAt

/-! ## An implicit-function formulation -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (p : κ → MvPolynomial (ι ⊕ κ) R)

/-- Vertical Jacobian determinant. -/
def jac (z : ι ⊕ κ → K) : K :=
  (Matrix.of fun i j => aeval z (pderiv (Sum.inr j) (p i))).det

/-- A regular solution over x. -/
def Solution (x : ι → K) (y : κ → K) : Prop :=
  (∀ i, aeval (Sum.elim x y) (p i) = 0) ∧ jac p (Sum.elim x y) ≠ 0

/-- The map `(x, y) ↦ (x, p(x, y))`. -/
def totalMap (z : ι ⊕ κ → K) : ι ⊕ κ → K :=
  Sum.elim (z ∘ Sum.inl) (fun i => aeval z (p i))

omit [DecidableEq κ] in
lemma continuous_totalMap : Continuous (totalMap (K := K) p) := by
  apply continuous_pi
  rintro (i|j)
  · exact continuous_apply _
  · exact (contDiff_aeval (n := 1) _).continuous

lemma continuous_jac : Continuous (jac (K := K) p) :=
  (continuous_matrix fun _ _ => (contDiff_aeval (n := 1) _).continuous).matrix_det

variable {p}

omit [Fintype ι] in
lemma Solution.total {x : ι → K} {y : κ → K} (h : Solution p x y) :
    totalMap p (Sum.elim x y) = Sum.elim x 0 := by
  funext i
  cases i with
  | inl _ => rfl
  | inr i => exact h.1 i

variable [CompleteSpace K]

lemma total_inverse {z : ι ⊕ κ → K} (h : jac p z ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ι ⊕ κ → K) (ι ⊕ κ → K),
      ⇑e = totalMap p ∧ z ∈ e.source ∧ ContDiffAt K ω e.symm (e z) := by
  classical
  let q := Sum.elim (X ∘ Sum.inl) p
  have he : totalMap p = fun y : ι ⊕ κ → K => fun i => aeval y (q i) := by
    funext y i
    cases i <;> simp [totalMap, q]
  rw [he]
  apply exists_inverse
  let M := Matrix.of fun i j => aeval z (pderiv j (q i))
  have h₁ : M.toBlocks₁₁ = 1 := by
    ext i j
    change aeval z (pderiv (.inl j) (X (.inl i))) = _
    simp [Matrix.one_apply, Pi.single_apply]
  have h₂ : M.toBlocks₁₂ = 0 := by
    ext i j
    change aeval z (pderiv (.inr j) (X (.inl i))) = 0
    simp
  change M.det ≠ 0
  rw [← M.fromBlocks_toBlocks, h₁, h₂, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul]
  exact h

/-- Through any regular solution there is a local analytic solution. -/
lemma Solution.local_exists {x : ι → K} {y : κ → K} (h : Solution p x y)
    {U : Set (ι ⊕ κ → K)} (hU : U ∈ 𝓝 (Sum.elim x y)) :
    ∃ g : (ι → K) → κ → K, g x = y ∧ ContDiffAt K ω g x ∧
      ∀ᶠ x' in 𝓝 x, Sum.elim x' (g x') ∈ U ∧ Solution p x' (g x') := by
  obtain ⟨e, he, hx, hcd⟩ := total_inverse h.2
  let i := fun x : ι → K => Sum.elim x (0 : κ → K)
  have hi : ContDiff K ω i := by
    apply contDiff_pi.mpr
    rintro (j|j)
    · exact contDiff_apply K K j
    · exact contDiff_const
  have ex : e (Sum.elim x y) = i x := he ▸ h.total
  let f := e.symm ∘ i
  let g := fun x => f x ∘ Sum.inr
  have fx : f x = Sum.elim x y := by simp [f, ← ex, e.left_inv hx]
  have hf : ContDiffAt K ω f x := by
    rw [ex] at hcd
    exact hcd.comp x hi.contDiffAt
  have ht : Tendsto f (𝓝 x) (𝓝 (Sum.elim x y)) := fx ▸ hf.continuousAt
  refine ⟨g, ?_, contDiffAt_pi.mpr fun j => contDiffAt_pi.mp hf (.inr j), ?_⟩
  · simp only [g, fx]; rfl
  have hit : ∀ᶠ x' in 𝓝 x, i x' ∈ e.target :=
    hi.continuous.continuousAt (e.open_target.mem_nhds (ex ▸ e.map_source hx))
  have hj : ∀ᶠ x' in 𝓝 x, jac p (f x') ≠ 0 :=
    ht.eventually ((continuous_jac _).continuousAt.eventually_ne h.2)
  have hu : ∀ᶠ x' in 𝓝 x, f x' ∈ U := ht hU
  filter_upwards [hit, hj, hu] with x' hx' hj' hu'
  have er : totalMap p (f x') = i x' := he ▸ e.right_inv hx'
  have ez : Sum.elim x' (g x') = f x' := by
    funext j
    cases j with
    | inl j => exact congrFun er.symm (.inl j)
    | inr j => rfl
  rw [Solution, ez]
  exact ⟨hu', fun j => congrFun er (.inr j), hj'⟩

/-- Uniqueness in a tube around a compact family of regular solutions. -/
lemma exists_uniq_nbhd {s : Set (ι → K)} (hs : IsCompact s)
    {f : (ι → K) → κ → K} (hf : ContinuousOn f s)
    (h : ∀ x ∈ s, Solution p x (f x)) :
    ∃ U : Set (ι ⊕ κ → K), IsOpen U ∧ (∀ x ∈ s, Sum.elim x (f x) ∈ U) ∧
      ∀ x y z, Sum.elim x y ∈ U → Sum.elim x z ∈ U →
        Solution p x y → Solution p x z → y = z := by
  let gr := fun x => Sum.elim x (f x)
  have hc : IsCompact (gr '' s) := by
    apply hs.image_of_continuousOn
    apply continuousOn_pi.mpr
    rintro (i|j)
    · exact (continuous_apply _).continuousOn
    · exact continuousOn_pi.mp hf j
  have inj : InjOn (totalMap p) (gr '' s) := by
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ e
    exact congrArg gr (funext fun i => congrFun e (.inl i))
  have loc : ∀ z ∈ gr '' s, ∃ U ∈ 𝓝 z, InjOn (totalMap p) U := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, he, hx', _⟩ := total_inverse (h x hx).2
    exact ⟨_, e.open_source.mem_nhds hx', he ▸ e.injOn⟩
  obtain ⟨U, hU, hU'⟩ :=
    inj.exists_mem_nhdsSet hc (fun _ _ => (continuous_totalMap _).continuousAt) loc
  refine ⟨interior U, isOpen_interior, fun x hx =>
    mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hU _ ⟨x, hx, rfl⟩), ?_⟩
  intro x y z hy hz hey hez
  have e := hU' (interior_subset hy) (interior_subset hz) (hey.total.trans hez.total.symm)
  exact funext fun j => congrFun e (.inr j)

/-- A compact family of regular solutions extends to an analytic family on an
open neighborhood. -/
lemma exists_extend {s : Set (ι → K)} (hs : IsCompact s)
    {f : (ι → K) → κ → K} (hf : ContinuousOn f s)
    (h : ∀ x ∈ s, Solution p x (f x)) :
    ∃ g, EqOn f g s ∧ ∃ t, IsOpen t ∧ s ⊆ t ∧ ContDiffOn K ω g t ∧
      ∀ x ∈ t, Solution p x (g x) := by
  obtain ⟨U, hU, hU', hu⟩ := exists_uniq_nbhd hs hf h
  let t := {x | ∃ y, Sum.elim x y ∈ U ∧ Solution p x y}
  have hst : s ⊆ t := fun x hx => ⟨_, hU' x hx, h x hx⟩
  have ex (x) (hx : x ∈ t) : ∃ y, Sum.elim x y ∈ U ∧ Solution p x y := hx
  choose! g hg hgs using ex
  have loc (x) (hx : x ∈ t) := (hgs x hx).local_exists (hU.mem_nhds (hg x hx))
  refine ⟨g, ?_, t, ?_, hst, ?_, hgs⟩
  · exact fun x hx => hu x _ _ (hU' x hx) (hg x (hst hx)) (h x hx) (hgs x (hst hx))
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨_, _, _, he⟩ := loc x hx
    exact he.mono fun _ h' => ⟨_, h'⟩
  · intro x hx
    obtain ⟨g', _, hc, he⟩ := loc x hx
    apply ContDiffAt.contDiffWithinAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [he] with z hz
    exact hu z _ _ (hg z ⟨_, hz⟩) hz.1 (hgs z ⟨_, hz⟩) hz.2

end OAI.NumberTheory.Transcendence.PolyImplicit
