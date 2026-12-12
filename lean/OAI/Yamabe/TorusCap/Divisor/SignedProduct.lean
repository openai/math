module

public import OAI.Yamabe.TorusCap.DivisorCharacter
public import OAI.Yamabe.Gauge.ActionOperations
public import OAI.Yamabe.Degree.ComplexDegree
import OAI.Yamabe.Degree.IsolatingZeros
import OAI.Yamabe.Degree.Deformation
import OAI.Yamabe.Degree.CokernelSpanning
import OAI.Yamabe.Degree.TransversePaths
import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Gauge.PairIndex
import OAI.Yamabe.Degree.FamilyContinuity
import OAI.Yamabe.Degree.FiniteRows
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.LocallyConstant.Basic

/-!
The signed count for a product of complex factors is the sum of the branch counts. A
transverse deformation separates the branches.
-/

namespace OAI

noncomputable section

open Filter Set
open scoped Topology ContDiff
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Degree

namespace Yamabe.TorusCap.Divisor

open Function

variable
  {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {a : AffineAction G X} {b : SmoothRepresentation G Y} {f : X → Y} {i : ℤ}
  {jg : ComplexStructure (Lie G)} {jx : ComplexStructure X} {jy : ComplexStructure Y} {j : ComplexStructure ℂ}
  {σ τ : G →G Circle} {s t : X → ℂ} {K : Set X}

def row (f : X → Y) (s : X → ℂ) : X → Y × ℂ :=
  fun x => (f x, s x)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedSpace ℝ Y] [CompleteSpace Y] in
@[local simp] theorem row_zero (f : X → Y) (s : X → ℂ) (x : X) :
    row f s x = 0 ↔ f x = 0 ∧ s x = 0 :=
  Prod.ext_iff

def rowRep (b : SmoothRepresentation G Y) (σ : G →G Circle) : SmoothRepresentation G (Y × ℂ) :=
  b.prod (characterRepresentation σ)

/-- The section for the residual complex line of character `σ`. -/
structure EquivariantFactor (a : AffineAction G X) (σ : G →G Circle) (s : X → ℂ) : Prop where
  equivariant : Equivariant a (characterRepresentation σ) s
  smooth : ContDiff ℝ ∞ s

omit [LieGroup G] [CompleteSpace X] in
theorem EquivariantFactor.mul (hs : EquivariantFactor a σ s) (ht : EquivariantFactor a τ t) :
    EquivariantFactor a (σ * τ) (s * t) := by
  refine ⟨fun g x => ?_, hs.smooth.mul ht.smooth⟩
  simp only [Pi.mul_apply, hs.equivariant g x, ht.equivariant g x, characterRepresentation_lin, SmoothGroupHom.mul_apply,
    Circle.coe_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem EquivariantFactor.shift (hs : EquivariantFactor a σ s) (hf : FredholmEquation a b f i) :
    FredholmEquation a (rowRep b σ) (row f s) (i - 2) := by
  have h := hf.add_row hs.equivariant hs.smooth
  rw [Complex.finrank_real_complex] at h
  exact h

theorem EquivariantFactor.global_problem (hs : EquivariantFactor a σ s)
    (hf : FredholmEquation a b f 2) :
    FredholmEquation a (rowRep b σ) (row f s) 0 :=
  hs.shift hf

/-! ## Independence of orientability -/

def rotated (e : Y ≃L[ℝ] Y) (z : ℂˣ) : (Y × ℂ) ≃L[ℝ] Y × ℂ :=
  e.prodCongr (ContinuousLinearEquiv.smulLeft z)

omit [CompleteSpace Y] in
theorem continuous_rotated (e : Y ≃L[ℝ] Y) :
    Continuous (fun z => (rotated e z).toContinuousLinearMap) :=
  (continuous_const (y := e.toContinuousLinearMap)).prod_mapL ℝ
    ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp Units.continuous_val)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem row_D (hf : ContDiff ℝ ∞ f) (hs : ContDiff ℝ ∞ s)
    (a : AffineAction G X) (x v : X) :
    (linearization a (row f s) x).D v = (fderiv ℝ f x v, fderiv ℝ s x v) :=
  DFunLike.congr_fun (((hf.differentiable (by simp) x).hasFDerivAt.prodMk
    (hs.differentiable (by simp) x).hasFDerivAt).fderiv) v

theorem respects_zero_iff
    (hf : FredholmEquation a b f i) (σ τ : G →G Circle)
    (o : OrientationField a (row f 0)) (x : X) (g : G) :
    InvariantOrientation a (rowRep b σ) (row f 0) o x g ↔ InvariantOrientation a (rowRep b τ) (row f 0) o x g := by
  have hs : EquivariantFactor a σ 0 := ⟨fun _ _ => (map_zero _).symm, contDiff_const⟩
  let P := linearization a (row f 0) x
  let Q := linearization a (row f 0) (a.act g x)
  have hp := (hs.shift hf).fredholm x
  have hq := (hs.shift hf).fredholm (a.act g x)
  let β := rotated (b.lin g)
  have hi (z : ℂˣ) : P.Iso Q (a.lin g) (β z) (Lie.Ad G g) := by
    have h := hf.equiv.iso g x
    refine ⟨h.gauge, fun v => ?_⟩
    dsimp only [P, Q]
    rw [row_D hf.sm hs.smooth, row_D hf.sm hs.smooth]
    refine Prod.ext (h.eqn v) ?_
    change fderiv ℝ (0 : X → ℂ) _ _ = (z : ℂ) * fderiv ℝ (0 : X → ℂ) _ _
    simp
  -- Vary the induced orientation continuously with z.
  let H z := P.isoTransport Q (a.lin g) (β z) (Lie.Ad G g) (o x)
  have hH : IsLocallyConstant H := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have hl : PairOrientationLimit (𝓝 z) (fun _ => Q) H Q (H z) :=
      (pairOrientationLimit_const hp (𝓝 z) (o x)).imap (hi z) (.of_forall hi)
        tendsto_const_nhds (continuous_rotated _).continuousAt tendsto_const_nhds
    simpa using hl.eventually_eq_iff (pairOrientationLimit_const hq (𝓝 z) (H z))
  have he (χ : G →G Circle) : (rowRep b χ).lin g = β (Circle.toUnits (χ g)) := by
    ext <;> rfl
  unfold InvariantOrientation
  rw [he σ, he τ]
  exact eq_iff_iff.mp (congrArg (fun y => y = o (a.act g x))
    (hH.apply_eq_of_preconnectedSpace _ _))

theorem orientable_zero (hf : FredholmEquation a b f i) (hs : EquivariantFactor a σ s) :
    Orientable a (rowRep b σ) (row f s) ↔ Orientable a (rowRep b σ) (row f 0) := by
  have h (r : ℝ) : EquivariantFactor a σ (r • s) := by
    refine ⟨fun g x => ?_, contDiff_const.smul hs.smooth⟩
    simp only [Pi.smul_apply, hs.equivariant g x, map_smul]
  have hc : ContDiff ℝ ∞ (Function.uncurry (fun r : ℝ => row f (r • s))) :=
    (hf.sm.comp contDiff_snd).prodMk (contDiff_fst.smul (hs.smooth.comp contDiff_snd))
  simpa only [one_smul, zero_smul] using
    family_orientable (fun r => (h r).shift hf)
      (fun _ _ => .of_contDiffAt hc.contDiffAt) 1 0

theorem orientable_iff (hf : FredholmEquation a b f i) (hs : EquivariantFactor a σ s)
    (ht : EquivariantFactor a τ t) :
    Orientable a (rowRep b σ) (row f s) ↔
      Orientable a (rowRep b τ) (row f t) := by
  rw [orientable_zero hf hs, orientable_zero hf ht]
  unfold Orientable PreservesOrientation
  simp_rw [respects_zero_iff hf σ τ]

/-! ## Transfer when branches are disjoint -/

omit [LieGroup G] in
omit [CompleteSpace X] [NormedSpace ℝ Y] [CompleteSpace Y] in
theorem isolatedLocus_branch
    (hk : IsolatedLocus a (row f s) K)
    (ht : Continuous t) (hne : ∀ x ∈ K, t x ≠ 0) :
    IsolatedLocus a (row f (s * t)) K where
  stable := hk.stable
  free := hk.free
  compact := hk.compact
  zero := by
    intro x hx
    obtain ⟨h1, h2⟩ := (row_zero ..).mp (hk.zero x hx)
    simp [h1, h2]
  isolated := by
    intro x hx
    filter_upwards [hk.isolated x hx, ht.continuousAt.eventually_ne (hne x hx)] with y hy hy'
    simpa [hy'] using hy

/-- On an island away from t=0, multiplication by t identifies the two
problems without a sign change. -/
theorem branch_degree
    (hf : FredholmEquation a b f 2) (hs : EquivariantFactor a σ s) (ht : EquivariantFactor a τ t)
    (hk : IsolatedLocus a (row f s) K) (hne : ∀ x ∈ K, t x ≠ 0)
    (hj : EssentiallyComplexSymbol a f jg jx jy) (hc : ∀ z w, j (z * w) = z * j w) :
    complexDegree a (rowRep b σ) (row f s) K jg jx (jy.prod j) =
      complexDegree a (rowRep b (σ * τ)) (row f (s * t)) K jg jx (jy.prod j) := by
  let A x := ContinuousLinearMap.prodMapL ℝ Y Y ℂ ℂ
    (.id ℝ Y, ContinuousLinearMap.mul ℝ ℂ (t x))
  have hu := hs.mul ht
  refine complexDegree_post_vary (hs.global_problem hf) hk (isolatedLocus_branch hk ht.smooth.continuous hne)
    (hj.row hf.sm hs.smooth j) (hj.row hf.sm hu.smooth j) A ?_ ?_
    (fun x => Prod.ext rfl (mul_comm ..)) ?_ ?_
  · intro g x y
    refine Prod.ext rfl ?_
    change t (a.act g x) * (characterRepresentation σ).lin g y.2 =
      (characterRepresentation (σ * τ)).lin g (t x * y.2)
    rw [ht.equivariant]
    simp only [characterRepresentation_lin, SmoothGroupHom.mul_apply, Circle.coe_mul]
    rw [mul_comm (↑(σ g) : ℂ) ↑(τ g)]
    exact mul_mul_mul_comm _ _ _ _
  · unfold A
    exact (ContinuousLinearMap.prodMapL ℝ Y Y ℂ ℂ).contDiff.comp
      ((contDiff_const (c := ContinuousLinearMap.id ℝ Y)).prodMk
        ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp ht.smooth))
  · intro x hx
    exact ⟨rotated (.refl ℝ Y) (Units.mk0 _ (hne x hx)), rfl,
      fun y => Prod.ext rfl (hc _ _).symm⟩
  · rw [absDegree?_eq_none_iff, absDegree?_eq_none_iff,
      and_iff_right (hs.global_problem hf), and_iff_right (hu.global_problem hf), orientable_iff hf hs hu]

theorem disjoint_degree {Ks Kt : Set X}
    (hf : FredholmEquation a b f 2) (hs : EquivariantFactor a σ s) (ht : EquivariantFactor a τ t)
    (hk : IsolatedLocus a (row f (s * t)) K)
    (hks : IsolatedLocus a (row f s) Ks) (hkt : IsolatedLocus a (row f t) Kt)
    (hes : Ks = zeros (row f s) K) (het : Kt = zeros (row f t) K)
    (hd : Disjoint Ks Kt)
    (hj : EssentiallyComplexSymbol a f jg jx jy) (hc : ∀ z w, j (z * w) = z * j w) :
    complexDegree a (rowRep b (σ * τ)) (row f (s * t)) K jg jx (jy.prod j) =
      complexDegree a (rowRep b σ) (row f s) Ks jg jx (jy.prod j) +
      complexDegree a (rowRep b τ) (row f t) Kt jg jx (jy.prod j) := by
  have hmem (x) : x ∈ Ks ↔ x ∈ K ∧ s x = 0 := by
    by_cases hx : x ∈ K
    · simp [hes, zeros, hx, ((row_zero ..).mp (hk.zero x hx)).1]
    · simp [hes, zeros, hx]
  have hmem' (x) : x ∈ Kt ↔ x ∈ K ∧ t x = 0 := by
    by_cases hx : x ∈ K
    · simp [het, zeros, hx, ((row_zero ..).mp (hk.zero x hx)).1]
    · simp [het, zeros, hx]
  have he : K = Ks ∪ Kt := by
    ext x
    rw [mem_union, hmem, hmem', ← and_or_left, Iff.comm, and_iff_left_iff_imp]
    exact fun hx => mul_eq_zero.mp ((row_zero ..).mp (hk.zero x hx)).2
  have hne (x) (hx : x ∈ Ks) : t x ≠ 0 :=
    fun he => disjoint_left.mp hd hx ((hmem' x).mpr ⟨((hmem x).mp hx).1, he⟩)
  have hne' (x) (hx : x ∈ Kt) : s x ≠ 0 :=
    fun he => disjoint_left.mp hd.symm hx ((hmem x).mpr ⟨((hmem' x).mp hx).1, he⟩)

  have hku := isolatedLocus_branch hks ht.smooth.continuous hne
  have hkt' := isolatedLocus_branch hkt hs.smooth.continuous hne'
  rw [mul_comm t s] at hkt'
  rw [he, branch_degree hf hs ht hks hne hj hc,
    branch_degree hf ht hs hkt hne' hj hc, mul_comm t s, mul_comm τ σ]
  exact complexDegree_union hku hkt' (hj.row hf.sm (hs.mul ht).smooth j) hd

/-! ## Smooth perturbations -/

section Families

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A smooth family of equations. -/
structure FredholmFamily (a : AffineAction G X) (b : SmoothRepresentation G Y) (F : P → X → Y)
    (i : ℤ) : Prop where
  global_problem (p : P) : FredholmEquation a b (F p) i
  smooth : ContDiff ℝ ∞ (uncurry F)

/-- For-generic-nearby-parameters statements, for a fixed p of interest. -/
abbrev genericNear (p : P) : Filter P := 𝓝 p ⊓ residual P

namespace FredholmFamily

variable {F : P → X → Y} {p : P} {K : P → Set X}

omit [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ P] in
theorem continuousFamily (h : FredholmFamily a b F i) (q : P) (x : X) :
    SmoothFamilyAt F q x :=
  .of_contDiffAt h.smooth.contDiffAt

omit [FiniteDimensional ℝ P] in
theorem deform (h : FredholmFamily a b F i)
    {k : Set X} (hk : IsolatedLocus a (F p) k) :
    ∃ K : P → Set X, K p = k ∧ ∀ᶠ q in 𝓝 p, IsolatedFamilyAt a F K q :=
  hk.deform (h.global_problem p).aGood (fun x _ => (h.global_problem p).fredholm x)
    (.of_forall fun q => (h.global_problem q).equiv)
    (fun _ _ => .of_forall fun _ => h.continuousFamily ..)

omit [FiniteDimensional ℝ P] in
/-- Continuing an island preserves the count. -/
theorem persists (h : FredholmFamily a b F i)
    (hk : ∀ᶠ q in 𝓝 p, IsolatedFamilyAt a F K q) (hs : ∀ q, EssentiallyComplexSymbol a (F q) jg jx jy) :
    ∀ᶠ q in genericNear p,
      IsolatedLocus a (F q) (K q) ∧
        complexDegree a b (F p) (K p) jg jx jy = complexDegree a b (F q) (K q) jg jx jy := by
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp hk
  have : PreconnectedSpace (Metric.ball p r) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball p r).isPreconnected
  apply Filter.Eventually.filter_mono inf_le_left
  filter_upwards [hk, Metric.ball_mem_nhds p hr] with q hq hqr
  refine ⟨hq.toIsolatedLocus, ?_⟩
  exact complexDegree_family (f := fun q : Metric.ball p r => F q) (K := fun q => K q)
    (fun q => ⟨_, h.global_problem q⟩)
    (fun q x => (h.continuousFamily q x).comp_param continuous_subtype_val.continuousAt)
    (fun q => (hr' q.property).comp continuous_subtype_val.continuousAt)
    (fun q => hs q)
    ⟨p, Metric.mem_ball_self hr⟩ ⟨q, hqr⟩

/-- Use submersivity for generic regularity along a continued island. -/
theorem transverse (h : FredholmFamily a b F i)
    (hk : ∀ᶠ q in 𝓝 p, IsolatedFamilyAt a F K q)
    (hs : ∀ x ∈ K p, Surjective (fderiv ℝ (uncurry F) (p, x))) :
    ∀ᶠ q in genericNear p, RegularZero (F q) (K q) ∧ IsolatedLocus a (F q) (K q) := by
  refine Filter.Eventually.and ?_ ((hk.mono fun _ hq => hq.toIsolatedLocus).filter_mono inf_le_left)
  exact Transversality.transverse (h.global_problem p).aGood hk.self_of_nhds.upper
    (hk.mono fun _ hq => hq.zero) hk.self_of_nhds.free
    (.of_forall fun q => (h.global_problem q).equiv)
    (fun _ _ => .of_forall fun _ => h.smooth.contDiffAt)
    (fun x _ => (h.global_problem p).fredholm x) hs

end FredholmFamily

theorem no_solutions (hf : FredholmEquation a b f i) (hi : i < 0)
    {K : Set X} (hk : IsolatedLocus a f K) (hr : RegularZero f K)
    {x} (hx : x ∈ K) : False := by
  have hg := hf.fredholm x
  have hfree := hf.equiv.free hf.aGood hg (hk.zero x hx) (hk.free x hx)
  have hleft := hfree.lift
  have hs := (hfree.surjective_augment_iff hleft).mpr (hr x hx)
  have hn := ContinuousLinearMap.index_nonneg_of_surjective hs
  rw [hg.index_augment hleft.adm, hf.index] at hn
  exact (not_le_of_gt hi) hn

end Families

/-! ## Perturb to disjoint branches -/

/-- The divisor law, with `k` the island of (f,s * t). -/
def ProductLaw (a : AffineAction G X) (b : SmoothRepresentation G Y) (σ τ : G →G Circle)
    (f : X → Y) (s t : X → ℂ) (k : Set X)
    (jg : ComplexStructure (Lie G)) (jx : ComplexStructure X) (jy : ComplexStructure Y) (j : ComplexStructure ℂ) : Prop :=
  complexDegree a (rowRep b (σ * τ)) (row f (s * t)) k jg jx (jy.prod j) =
    complexDegree a (rowRep b σ) (row f s) (zeros (row f s) k) jg jx (jy.prod j) +
    complexDegree a (rowRep b τ) (row f t) (zeros (row f t) k) jg jx (jy.prod j)

variable {k : Set X}

section Perturb

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {F : P → X → Y} {S T : P → X → ℂ}

/-- The law follows from the existence of a family perturbing all data
jointly that is submersive along the chosen island. -/
theorem productLaw_of_submersive
    (hf : ∀ p, FredholmEquation a b (F p) 2)
    (hs : ∀ p, EquivariantFactor a σ (S p)) (ht : ∀ p, EquivariantFactor a τ (T p))
    (hsm : ContDiff ℝ ∞ (uncurry (fun p => row (row (F p) (S p)) (T p))))
    (hk : IsolatedLocus a (row (F 0) (S 0 * T 0)) k)
    (hj : ∀ p, EssentiallyComplexSymbol a (F p) jg jx jy)
    (hc : ∀ z w, j (z * w) = z * j w)
    (hsub : ∀ x ∈ k,
      Surjective (fderiv ℝ (uncurry (fun p => row (row (F p) (S p)) (T p))) (0, x))) :
    ProductLaw a b σ τ (F 0) (S 0) (T 0) k jg jx jy j := by
  let A p := row (F p) (S p)
  let B p := row (F p) (T p)
  let C p := row (F p) (S p * T p)
  let J p := row (row (F p) (S p)) (T p)
  change ContDiff ℝ ∞ (uncurry J) at hsm
  have hA : FredholmFamily a (rowRep b σ) A 0 :=
    ⟨fun p => (hs p).global_problem (hf p), hsm.fst⟩
  have hB : FredholmFamily a (rowRep b τ) B 0 :=
    ⟨fun p => (ht p).global_problem (hf p), hsm.fst.fst.prodMk hsm.snd⟩
  have hC : FredholmFamily a (rowRep b (σ * τ)) C 0 :=
    ⟨fun p => ((hs p).mul (ht p)).global_problem (hf p), hsm.fst.fst.prodMk (hsm.fst.snd.mul hsm.snd)⟩
  have hJ : FredholmFamily a (rowRep (rowRep b σ) τ) J (-2) :=
    ⟨fun p => (ht p).shift (hA.global_problem p), hsm⟩
  have zac (p x) : A p x = 0 → C p x = 0 := by
    simp only [A, C, row_zero, Pi.mul_apply]
    rintro ⟨h, h'⟩
    rw [h, h', zero_mul]; exact ⟨rfl, rfl⟩
  have zbc (p x) : B p x = 0 → C p x = 0 := by
    simp only [B, C, row_zero, Pi.mul_apply]
    rintro ⟨h, h'⟩
    rw [h, h', mul_zero]; exact ⟨rfl, rfl⟩
  have zjc (p x) (h : J p x = 0) : C p x = 0 :=
    zac _ _ (congrArg Prod.fst h)

  -- Continue the island of C and cut out the branch sub-islands.
  obtain ⟨K, rfl, hK⟩ := hC.deform hk

  have hKa : ∀ᶠ p in 𝓝 (0 : P), IsolatedFamilyAt a A (fun p => zeros (A p) (K p)) p :=
    hK.mono fun _ h => h.zeros (fun p => (hA.global_problem p).equiv) hA.smooth.continuous zac
  have hKb : ∀ᶠ p in 𝓝 (0 : P), IsolatedFamilyAt a B (fun p => zeros (B p) (K p)) p :=
    hK.mono fun _ h => h.zeros (fun p => (hB.global_problem p).equiv) hB.smooth.continuous zbc
  have hKj : ∀ᶠ p in 𝓝 (0 : P), IsolatedFamilyAt a J (fun p => zeros (J p) (K p)) p :=
    hK.mono fun _ h => h.zeros (fun p => (hJ.global_problem p).equiv) hJ.smooth.continuous zjc

  have ev :=
    (hC.persists hK fun p => (hj p).row (hf p).sm ((hs p).mul (ht p)).smooth j).and <|
    (hA.persists hKa fun p => (hj p).row (hf p).sm (hs p).smooth j).and <|
    (hB.persists hKb fun p => (hj p).row (hf p).sm (ht p).smooth j).and <|
    hJ.transverse hKj fun x hx => hsub x hx.1
  have : (genericNear (0 : P)).NeBot := Transversality.residual_neBot _
  obtain ⟨p, ⟨ic, dc⟩, ⟨ia, da⟩, ⟨ib, db⟩, rj, ij⟩ := ev.exists

  -- At that parameter, the two divisors are disjoint, since J has negative index.
  have disj : Disjoint (zeros (A p) (K p)) (zeros (B p) (K p)) := by
    rw [disjoint_left]
    rintro x ⟨hx, ha : A p x = 0⟩ ⟨-, hb : B p x = 0⟩
    have hb' := congrArg Prod.snd hb
    have hj : J p x = 0 := Prod.ext ha hb'
    exact no_solutions (hJ.global_problem p) (by decide) ij rj (x := x) ⟨hx, hj⟩

  rw [ProductLaw, dc, da, db]
  exact disjoint_degree (hf p) (hs p) (ht p) ic ia ib rfl rfl disj (hj p) hc

end Perturb

theorem exists_joint_perturbation (hf : FredholmEquation a b f i)
    (hj : EssentiallyComplexSymbol a f jg jx jy)
    (hc : IsCompact (a.orbitProjection '' k)) (hfree : ∀ x ∈ k, a.Free x) :
    ∃ (n : ℕ) (F : (Fin n → ℝ) → X → Y), F 0 = f ∧
      (∀ p, FredholmEquation a b (F p) i) ∧
      (∀ p, EssentiallyComplexSymbol a (F p) jg jx jy) ∧ ContDiff ℝ ∞ (uncurry F) ∧
      (∀ x ∈ k, Surjective (fderiv ℝ (uncurry F) (0, x))) := by
  obtain ⟨n, ν, h, hs⟩ := Transversality.exists_spanning hf.aGood hf.bGood hc hfree
    (fun _ _ => hf.sm.contDiffAt) hf.equiv (fun _ _ => hf.fredholm _)
  have sm (p) := h.sm.clm_apply (contDiff_const (c := p))
  have comp (p x) :
      IsCompactOperator (fderiv ℝ (fun x => f x + ν x p) x - fderiv ℝ f x) := by
    rw [fderiv_fun_add (hf.sm.differentiable (by simp) x) ((sm p).differentiable (by simp) x),
      add_sub_cancel_left]
    exact h.compact p x
  refine ⟨n, fun p x => f x + ν x p, by simp, fun p => ?_, fun p x => ?_,
    (hf.sm.comp contDiff_snd).add ((h.sm.comp contDiff_snd).clm_apply contDiff_fst),
    fun x hx => (hs x hx).surjective hf.sm.contDiffAt h.sm⟩
  · refine hf.perturb ?_ (hf.sm.add (sm p)) (comp p)
    intro g x
    exact (congrArg₂ (· + ·) (hf.equiv g x) (h.equiv p g x)).trans (map_add _ _ _).symm
  · exact ⟨(hj x).1, (hj x).2.congr (Index.CompactDifference.symm (comp p x))⟩

/-- Extract data for the base and last row from the extended problem. -/
theorem remove_factor {s : X → ℂ} (h : FredholmEquation a (rowRep b σ) (row f s) i) :
    FredholmEquation a b f (i + 2) ∧ EquivariantFactor a σ s := by
  have h' := h.del_row
  rw [Complex.finrank_real_complex] at h'
  exact ⟨h', fun g x => congrArg Prod.snd (h.equiv g x), h.sm.snd⟩

theorem productLaw_two (hf : FredholmEquation a b f 2) (hs : EquivariantFactor a σ s)
    (ht : EquivariantFactor a τ t)
    (hk : IsolatedLocus a (row f (s * t)) k)
    (hfj : EssentiallyComplexSymbol a f jg jx jy)
    (hc : ∀ z w, j (z * w) = z * j w) :
    ProductLaw a b σ τ f s t k jg jx jy j := by
  -- Find a perturbation for the joint problem J = (f,s,t), submersive
  -- along the whole island k (including points where J ≠ 0).
  obtain ⟨n, J, hj0, hj, hjj, hsm, hsub⟩ :=
    exists_joint_perturbation (ht.shift (hs.global_problem hf))
      ((hfj.row hf.sm hs.smooth j).row (hs.global_problem hf).sm ht.smooth j)
      hk.compact hk.free
  let F p x := (J p x).1.1
  let S p x := (J p x).1.2
  let T p x := (J p x).2
  change ∀ p, FredholmEquation a _ (row (row (F p) (S p)) (T p)) _ at hj
  have ht' (p) := remove_factor (hj p)
  have hs' (p) := remove_factor (ht' p).1
  have hf0 : F 0 = f := by funext x; dsimp only [F]; rw [hj0]; rfl
  have hs0 : S 0 = s := by funext x; dsimp only [S]; rw [hj0]; rfl
  have ht0 : T 0 = t := by funext x; dsimp only [T]; rw [hj0]; rfl
  rw [← hf0, ← hs0, ← ht0] at hk ⊢
  exact productLaw_of_submersive (fun p => (hs' p).1) (fun p => (hs' p).2)
    (fun p => (ht' p).2) hsm hk
    (fun p => ((hjj p).fst (hj p).sm).fst (ht' p).1.sm) hc hsub

omit [CompleteSpace X] in
theorem zero_of_index (hf : FredholmEquation a b f i) (hi : i ≠ 0) :
    complexDegree a b f k jg jx jy = 0 := by
  have h : ¬ FredholmEquation a b f 0 := fun h => hi ((hf.index 0).symm.trans (h.index 0))
  simp [complexDegree, h]

theorem productLaw (hf : FredholmEquation a b f i) (hs : EquivariantFactor a σ s)
    (ht : EquivariantFactor a τ t)
    (hk : IsolatedLocus a (row f (s * t)) k)
    (hfj : EssentiallyComplexSymbol a f jg jx jy)
    (hc : ∀ z w, j (z * w) = z * j w) :
    ProductLaw a b σ τ f s t k jg jx jy j := by
  by_cases hi : i = 2
  · subst i
    exact productLaw_two hf hs ht hk hfj hc
  · have hi' : i - 2 ≠ 0 := sub_ne_zero.mpr hi
    rw [ProductLaw, zero_of_index ((hs.mul ht).shift hf) hi',
      zero_of_index (hs.shift hf) hi', zero_of_index (ht.shift hf) hi', add_zero]

/-! ## Conclusion -/

public theorem product_signedDegree
    {A : Set X}
    (hf : FredholmEquation a b f i)
    (es : Equivariant a (characterRepresentation σ) s) (hs : ContDiff ℝ ∞ s)
    (et : Equivariant a (characterRepresentation τ) t) (ht : ContDiff ℝ ∞ t)
    (h : IsolatedLocus a (fun x => (f x, s x * t x)) (zeros (fun x => (f x, s x * t x)) A))
    (hj : EssentiallyComplexSymbol a f jg jx jy) (j : ComplexStructure ℂ)
    (hcomm : ∀ z w, j (z * w) = z * j w) :
    complexDegree a (b.prod (characterRepresentation (σ * τ)))
        (fun x => (f x, s x * t x)) (zeros (fun x => (f x, s x * t x)) A) jg jx (jy.prod j) =
      complexDegree a (b.prod (characterRepresentation σ))
        (fun x => (f x, s x)) (zeros (fun x => (f x, s x)) A) jg jx (jy.prod j) +
      complexDegree a (b.prod (characterRepresentation τ))
        (fun x => (f x, t x)) (zeros (fun x => (f x, t x)) A) jg jx (jy.prod j) := by
  let K := zeros (row f (s * t)) A
  have hl := productLaw hf (show EquivariantFactor _ _ _ from ⟨es, hs⟩) ⟨et, ht⟩ (k := K) h hj hcomm
  have hs' : zeros (row f s) K = zeros (row f s) A := by
    ext x
    simp [K, zeros]
    tauto
  have ht' : zeros (row f t) K = zeros (row f t) A := by
    ext x
    simp [K, zeros]
    tauto
  rw [ProductLaw, hs', ht'] at hl
  exact hl

end Yamabe.TorusCap.Divisor

end

end OAI
