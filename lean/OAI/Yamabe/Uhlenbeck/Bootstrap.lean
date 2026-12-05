module

public import OAI.Yamabe.Uhlenbeck.PolynomialBootstrap
public import OAI.Yamabe.Uhlenbeck.EnergyThreshold
import OAI.Yamabe.Uhlenbeck.GaugeCalculus
import OAI.Yamabe.Uhlenbeck.HardyDiracEstimate
import OAI.Yamabe.Uhlenbeck.LpMorrey
import OAI.Yamabe.Uhlenbeck.LpUniform

namespace OAI

/-!
# Full local regularity

Use `BootstrapData.BootstrapHypotheses` and invoke `BootstrapHypotheses.boundedCurv` or `PolynomialOrder.boundedJet` for
`poly_q`, `poly_w` or any other weighted field.
-/

set_option autoImplicit false

/-!
## Exponent bookkeeping for bootstrapping

IntegrabilityOrder k controls jets of length ≤ k. (Length k has weight k + 1.)

* Lower weights have L∞, except (if k > 0) weight k which has L⁸.
* Peak weight k + 1 starts with L²; Hardy upgrades first to L⁴ (giving also
  the next generation in L²), then to L⁸.
* Morrey can now upgrade weight k to L∞, completing the stage.

Throughout the first two states this control is compositional for products
of total weight ≤ k + 1; in the one corner case 1+1=2 use 1/8+1/8=1/4.
-/

noncomputable section
namespace Yamabe.Uhlenbeck.Estimates.BootstrapData.Flow
open scoped ENNReal

/-- Exponent controlled at weight n at stage k (n ≤ k + 1) with peak value p. -/
def expo (k : ℕ) (p : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  if n = 0 ∨ n < k then ∞ else if n = k then 8 else p

variable {k m n : ℕ} {p : ℝ≥0∞}

theorem expo_top (h : n = 0 ∨ n < k) : expo k p n = ∞ :=
  ite_eq_left h

theorem expo_eight (h : n = k) (h0 : n ≠ 0) : expo k p n = 8 := by
  simp [expo, ← h, h0]

theorem expo_peak (h : n = k + 1) : expo k p n = p := by
  rw [expo, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem one_le_expo (hp : 1 ≤ p) : 1 ≤ expo k p n := by
  unfold expo
  split
  · exact le_top
  split
  · norm_num
  · exact hp

theorem expo_anti (hp : p ≤ 4) (h : n ≤ m) : expo k p m ≤ expo k p n := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  by_cases hn : n = 0 ∨ n < k
  · exact le_of_le_of_eq le_top (expo_top hn).symm
  have hkm : k < m := by omega
  unfold expo
  rw [ite_eq_right (by omega), ite_eq_right hkm.ne', ite_eq_right hn]
  split
  · exact hp.trans (by norm_num)
  · exact le_rfl

theorem expo_holder (hp : p ≤ 4) (h : n + m ≤ k + 1) :
    ∃ r, ENNReal.HolderTriple (expo k p n) (expo k p m) r ∧ expo k p (n + m) ≤ r := by
  by_cases hn : n = 0 ∨ n < k
  · rw [expo_top hn]
    exact ⟨expo k p m, inferInstance, expo_anti hp (by omega)⟩
  by_cases hm : m = 0 ∨ m < k
  · rw [expo_top hm]
    exact ⟨expo k p n, inferInstance, expo_anti hp (by omega)⟩
  rw [expo_peak (n := n + m) (by omega), expo_eight (n := n) (by omega) (by omega),
    expo_eight (n := m) (by omega) (by omega)]
  exact ⟨4, inferInstance, hp⟩

variable {α : Type}

/-- IntegrabilityOrder k with peak exponent p, where J states control of a jet at
a given exponent. -/
def IntegrabilityOrder (J : List α → ℝ≥0∞ → Prop) (k : ℕ) (p : ℝ≥0∞) : Prop :=
  ∀ L : List α, L.length ≤ k → J L (expo k p (L.length + 1))

theorem IntegrabilityOrder.peak {J : List α → ℝ≥0∞ → Prop} (h : IntegrabilityOrder J k p) (L : List α)
    (hL : L.length = k) : J L p := by
  simpa only [hL, expo_peak rfl] using h L hL.le

theorem bootstrap (J : List α → ℝ≥0∞ → Prop) (init : J [] 2)
    (hardy : ∀ k, IntegrabilityOrder J k 2 →
      ∀ L : List α, L.length = k → J L 4 ∧ ∀ j, J (j :: L) 2)
    (upgrade : ∀ k, IntegrabilityOrder J k 4 → ∀ L : List α, L.length = k → J L 8)
    (morrey : ∀ L, J L 8 → (∀ j, J (j :: L) 8) → J L ∞) :
    ∀ L, J L ∞ := by
  suffices hall : ∀ k, IntegrabilityOrder J k 2 by
    intro L
    have h := hall (L.length + 2) L (by omega)
    rwa [expo_top (.inr (by omega))] at h
  intro k
  induction k with
  | zero =>
    intro L h
    have hL : L = [] := by simpa using h
    simpa only [hL, List.length_nil, expo_peak rfl] using init
  | succ k hk =>
    have better := hardy k hk
    have four : IntegrabilityOrder J k 4 := by
      intro L h
      rcases eq_or_lt_of_le h with e | lt
      · rw [e, expo_peak rfl]
        exact (better L e).1
      · have h' : expo k 4 (L.length + 1) = expo k 2 (L.length + 1) := by
          unfold expo; split <;> first | rfl | rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        rw [h']
        exact hk L h
    have peak := upgrade k four
    intro L h
    rcases eq_or_lt_of_le h with e | h
    · rw [e, expo_peak rfl]
      cases L with
      | nil => simp at e
      | cons j L => exact (better L (by simpa using e)).2 j
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | lt
    · rw [e, expo_eight rfl (by omega)]
      exact peak L e
    rw [expo_top (.inr (by omega))]
    have lower := hk L lt.le
    rcases eq_or_lt_of_le (show L.length + 1 ≤ k from lt) with e | e
    · rw [expo_eight e (by omega)] at lower
      exact morrey L lower (fun j => peak (j :: L) e)
    · rwa [expo_top (.inr e)] at lower

end Yamabe.Uhlenbeck.Estimates.BootstrapData.Flow

public section
namespace Yamabe.Uhlenbeck.Estimates.BootstrapData
open Yamabe.Manifolds Yamabe.Uhlenbeck.RadialGauge Filter Set MeasureTheory
open scoped ENNReal Yamabe.NormedInstances

variable {ι G Q W : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [FiniteDimensional ℝ (Lie G)]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

variable {b : BootstrapData ι G Q W}
  {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {τ : G →G (T ≃L[ℝ] T)}
  {n m : ℕ} {f g : ι → E4 → T}

/-!
## Hypotheses for the bootstrap theorem
-/

@[expose] section

/-- Permitted uniform deviation of the frame from the Euclidean one. -/
def frameThresh : ℝ := hardySmall / 4

variable (b)
variable (e : Fin 4 → FilterLimit b.filter × E4 → E4) (c : Fin 4 → W →L[ℝ] W)

/-- Dirac operator using given frame and Clifford symbol. -/
def dirac (u : ι → E4 → W) : ι → E4 → W :=
  fun i x => ∑ j, c j (covariantDeriv (b.bundle i) (b.connection i) b.symbol (e j (.at i, x)) (u i) x)

/-- Hypotheses for full regularity. -/
structure BootstrapHypotheses : Prop where
  valid : b.EventuallySmooth
  bounded : b.FieldBounded
  grad : b.PolynomialGradient
  l2Bound : InteriorLpBound b.filter b.punctured b.radius 2 b.w
  orth : ∀ g : G, ∀ v : W, ‖b.symbol g v‖ = ‖v‖
  eLim : ∀ j, ∀ x : E4, ‖x‖ < b.radius → SmoothAt ⊤ (e j) (.limitPoint, x)
  eEv : ∀ᶠ i in b.filter, ∀ j, ∀ x ∈ b.dom, SmoothAt ⊤ (e j) (.at i, x)
  close : ∀ᶠ i in b.filter, ∀ j, ∀ x ∈ b.dom, ‖e j (.at i, x) - E4.basis j‖ ≤ frameThresh
  cliff : Clifford c
  equiv : ∀ j (g : G) v, c j (b.symbol g v) = b.symbol g (c j v)
  small : ∀ᶠ i in b.filter, ∀ k j,
    LpBound (volume.restrict b.dom) 2 (curvatureComponents (b.bundle i) (b.connection i) k j)
      (hardySmall / (1 + ‖b.symbol.dLie‖))
  curvature : ∀ k j, b.PolynomialOrder (Lie.Ad G) 1 (fun i => curvatureComponents (b.bundle i) (b.connection i) k j)
  dirac : b.PolynomialOrder b.symbol 1 (b.dirac e c b.w)

end

lemma frameThresh_pos : 0 < frameThresh := by
  exact div_pos hardySmall_pos (by norm_num)

variable {e : Fin 4 → FilterLimit b.filter × E4 → E4} {c : Fin 4 → W →L[ℝ] W}

/-!
## Dirac differentiation preserves weight on pure jets

Apply the commutator gain while passing D = ∑ cⱼ ∇_{eⱼ} across the
outermost derivative: D∇_X u = ∇_X Du − ∑ cⱼ [∇_X,∇_{eⱼ}]u.
The cⱼ commute with the connection, crucial here. Iterating this
starting at w gives all coordinate jets of w.
-/

private lemma BootstrapHypotheses.base (hb : b.BootstrapHypotheses e c) (j : Fin 4) :
    b.SmoothCoefficient (e j) :=
  ⟨hb.eLim j, hb.eEv.mono fun _ hi => hi j⟩

/-- If a field and its Dirac both have weight ≤ n, one covariant
derivative produces the same property at weight n + 1. -/
private lemma BootstrapHypotheses.dirac_step (hb : b.BootstrapHypotheses e c) {u : ι → E4 → W}
    (h : b.PolynomialOrder b.symbol n u) (hd : b.PolynomialOrder b.symbol n (b.dirac e c u))
    {X : FilterLimit b.filter × E4 → E4} (hX : b.SmoothCoefficient X) :
    b.PolynomialOrder b.symbol (n + 1) (b.dirac e c (b.D b.symbol X u)) := by
  have herr := PolynomialOrder.sum_all fun j =>
    (h.covariantDeriv_comm hb.valid hb.grad hb.curvature hX (hb.base j)).lin b.symbol (c j) (hb.equiv j)
  refine ((hd.covariantDeriv hb.valid hb.grad hX.field).sub herr).congr ?_

  have hs (j : Fin 4) : ∀ᶠ i in b.filter, SmoothSection (b.bundle i) b.symbol (b.D b.symbol (e j) u i) b.dom :=
    (h.covariantDeriv hb.valid hb.grad (hb.base j).field).sec hb.valid

  filter_upwards [hb.valid, eventually_all.mpr hs] with i hi hsi x hx
  let a := X (.at i, x)
  have heq :
      covariantDeriv (b.bundle i) (b.connection i) b.symbol a (b.dirac e c u i) x =
        ∑ j, c j (b.D b.symbol X (b.D b.symbol (e j) u) i x) := by
    refine (covariantDeriv_sum' hi.1 (fun j => (hsi j).linear b.symbol (c j) (hb.equiv j)) hx a).trans ?_
    exact Finset.sum_congr rfl fun j _ =>
      covariantDeriv_linear hi.1 (hsi j) b.symbol (c j) (hb.equiv j) hx a
  rw [heq]
  simp only [map_sub, Finset.sum_sub_distrib, sub_sub_cancel]
  rfl

private lemma BootstrapHypotheses.dirac_jet (hb : b.BootstrapHypotheses e c) (L : List (Fin 4)) :
    b.PolynomialOrder b.symbol (L.length + 1) (b.dirac e c (b.covariantJetFamily L)) := by
  induction L with
  | nil => exact hb.dirac
  | cons j L ih =>
    have hs := hb.dirac_step (.covariantJetFamily L) ih (.const (E4.basis j))
    exact hs

/-!
## Analytic estimate for the variable frame Dirac operator

The pointwise gradient error in comparing D with the constant frame
operator is within the Hardy threshold; the rest is an application
of the Hardy and Morrey estimates.
-/

private lemma op_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : E4 →L[ℝ] V) : ‖L‖ ≤ ∑ j, ‖L (E4.basis j)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
  calc
    ‖L x‖ = ‖∑ j, x j • L (E4.basis j)‖ := by
      conv_lhs => rw [← E4.sum_smul_basis x, map_sum]
      simp only [map_smul]
    _ ≤ ∑ j, ‖x j • L (E4.basis j)‖ := norm_sum_le ..
    _ ≤ _ := by
      rw [mul_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (E4.norm_apply_le x j) (norm_nonneg _)

omit [FiniteDimensional ℝ W] in
private lemma op_compare (L : E4 →L[ℝ] W) (hc : Clifford c)
    {v : Fin 4 → E4} (h : ∀ j, ‖v j - E4.basis j‖ ≤ frameThresh) :
    ‖∑ j, c j (L (E4.basis j))‖ ≤
      ‖∑ j, c j (L (v j))‖ + hardySmall * ∑ j, ‖L (E4.basis j)‖ := by
  have niso (j : Fin 4) (x : W) : ‖c j x‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simpa [ite_pow, ite_smul] using hc (fun i => if i = j then 1 else 0) x
  have hd (j : Fin 4) :
      ‖c j (L (E4.basis j)) - c j (L (v j))‖ ≤ frameThresh * ∑ k, ‖L (E4.basis k)‖ := by
    rw [norm_sub_rev, ← map_sub, niso, ← map_sub, mul_comm]
    exact (L.le_opNorm _).trans (mul_le_mul (op_bound L) (h j) (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  rw [add_comm]
  apply (norm_le_norm_sub_add _ _).trans
  gcongr
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum fun j _ => hd j).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq
  rw [← mul_assoc, frameThresh]
  ring

private lemma BootstrapHypotheses.op (hb : b.BootstrapHypotheses e c) (u : ι → E4 → W) :
    ∀ᶠ i in b.filter, ∀ x ∈ b.dom, ‖∑ j, c j (dv (b.bundle i) (b.connection i) b.symbol j (u i) x)‖ ≤
      ‖b.dirac e c u i x‖ + hardySmall * ∑ j, ‖dv (b.bundle i) (b.connection i) b.symbol j (u i) x‖ :=
  hb.close.mono fun i hi x hx =>
    op_compare (((b.bundle i).push b.symbol).covariantDerivative (Connection.push b.symbol (b.connection i)) (u i) x)
      hb.cliff (v := fun j => e j (.at i, x)) (fun j => hi j x hx)

variable {u : ι → E4 → W}

private lemma BootstrapHypotheses.estimate (hb : b.BootstrapHypotheses e c)
    (hs : ∀ᶠ i in b.filter, SmoothSection (b.bundle i) b.symbol (u i) b.dom) :
    (InteriorLpBound b.filter b.punctured b.radius 2 u → InteriorLpBound b.filter b.punctured b.radius 2 (b.dirac e c u) →
      InteriorLpBound b.filter b.punctured b.radius 4 u ∧
      ∀ j, InteriorLpBound b.filter b.punctured b.radius 2 (fun i => dv (b.bundle i) (b.connection i) b.symbol j (u i))) ∧
    (InteriorLpBound b.filter b.punctured b.radius 4 u → InteriorLpBound b.filter b.punctured b.radius 4 (b.dirac e c u) →
      InteriorLpBound b.filter b.punctured b.radius 8 u) := by
  have h := hardy (h := fun i x => ‖b.dirac e c u i x‖) (hb.valid.mono fun _ hi => hi.1)
    hb.orth hs hb.cliff hb.equiv hb.small (hb.op u)
  exact ⟨fun hu hd => h.1 hu hd.norm, fun hu hd => h.2 hu hd.norm⟩

private lemma BootstrapHypotheses.cont_norm (hb : b.BootstrapHypotheses e c)
    (hs : ∀ᶠ i in b.filter, SmoothSection (b.bundle i) b.symbol (u i) b.dom) :
    ∀ᶠ i in b.filter, ContinuousOn (fun x => ‖u i x‖) b.dom := by
  exact hs.mono fun _ hi => hi.continuousOn_norm hb.orth

private lemma BootstrapHypotheses.morrey (hb : b.BootstrapHypotheses e c)
    (hs : ∀ᶠ i in b.filter, SmoothSection (b.bundle i) b.symbol (u i) b.dom)
    (hu : InteriorLpBound b.filter b.punctured b.radius 8 u)
    (hd : ∀ j, InteriorLpBound b.filter b.punctured b.radius 8 (fun i => dv (b.bundle i) (b.connection i) b.symbol j (u i))) :
    InteriorLpBound b.filter b.punctured b.radius ∞ u := by
  have h := (InteriorLpBound.sum_all (fun j => (hd j).norm)).const_mul 2
  refine (hu.weaken (q := 2) (by norm_num)).morrey h ?_ ?_
  · exact hs.mono fun _ hi => (hi.contDiffOn_norm_sq hb.orth).of_le (by simp)
  · refine (hb.valid.and hs).mono fun i hi x hx => (op_bound _).trans ?_
    rw [Real.norm_of_nonneg (by positivity), ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [covariantDeriv_fderiv_norm_sq hi.1.1 hi.2 hb.orth hx, norm_mul, Real.norm_of_nonneg (by norm_num),
      mul_comm ‖u i x‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm ..) (by norm_num)

/-!
## Interior integrability of weighted fields
-/

open Flow

/-- Uniform Lᵖ bounds on the indicated jet of w. -/
private abbrev JetBound (b : BootstrapData ι G Q W) (L : List (Fin 4)) (p : ℝ≥0∞) : Prop :=
  InteriorLpBound b.filter b.punctured b.radius p (b.covariantJetFamily L)

variable {k : ℕ} {p : ℝ≥0∞}

omit [FiniteDimensional ℝ (Lie G)] in
/-- Through peak exponent 4, the interior bounds on jets
propagate to all fields in the same filtration. -/
private lemma PolynomialOrder.interiorLpBound (h : b.PolynomialOrder τ n f) (hb : b.FieldBounded)
    (hp : 1 ≤ p) (hp' : p ≤ 4)
    (hj : IntegrabilityOrder b.JetBound k p) (hn : n ≤ k + 1) :
    InteriorLpBound b.filter b.punctured b.radius (expo k p n) f := by
  induction h with
  | coeff h =>
    refine InteriorLpBound.of_interior_bound fun s hs hsr => ?_
    obtain ⟨C, -, hC⟩ := h.bound hb s hs hsr
    exact ⟨C, hC⟩
  | covariantJetFamily L => exact hj L (by omega)
  | mono _ hnm ih => exact (ih (hnm.trans hn)).weaken (expo_anti hp' hnm)
  | congr _ he ih => exact (ih hn).congr he
  | @add _ _ _ _ _ n _ _ _ _ ih ih' =>
    have : Fact (1 ≤ expo k p n) := ⟨one_le_expo hp⟩
    exact (ih hn).add (ih' hn)
  | lin _ _ A _ ih => exact (ih hn).linear A
  | bil _ _ _ B _ ih ih' =>
    obtain ⟨r, hr, hr'⟩ := expo_holder hp' hn
    exact (((ih (by omega)).linear B).clm_apply (ih' (by omega))).weaken hr'

omit [FiniteDimensional ℝ (Lie G)] in
private lemma PolynomialOrder.interiorLpBound_peak (h : b.PolynomialOrder τ n f) (hb : b.FieldBounded)
    (hp : 1 ≤ p) (hp' : p ≤ 4)
    (hj : IntegrabilityOrder b.JetBound k p) (hn : n = k + 1) :
    InteriorLpBound b.filter b.punctured b.radius p f := by
  simpa only [expo_peak hn] using h.interiorLpBound hb hp hp' hj hn.le

/-! ## Bootstrapping -/

/-- L∞ bootstrap on the distinguished jets. -/
private theorem BootstrapHypotheses.bootstrap (hb : b.BootstrapHypotheses e c) :
    ∀ L, b.JetBound L ∞ := by
  have hs := fun L => (PolynomialOrder.covariantJetFamily L).sec hb.valid
  refine Flow.bootstrap _ hb.l2Bound ?_ ?_ ?_
  · intro k hk L hL
    exact (hb.estimate (hs L)).1 (hk.peak L hL)
      ((hb.dirac_jet L).interiorLpBound_peak hb.bounded (by norm_num) (by norm_num) hk (by rw [hL]))
  · intro k hk L hL
    exact (hb.estimate (hs L)).2 (hk.peak L hL)
      ((hb.dirac_jet L).interiorLpBound_peak hb.bounded (by norm_num) (by norm_num) hk (by rw [hL]))
  · intro L hu hd
    exact hb.morrey (hs L) hu hd

/-- Pointwise bounds extend even to non-orthogonal representations. -/
private theorem PolynomialOrder.bounded (h : b.PolynomialOrder τ n f) (hb : b.BootstrapHypotheses e c)
    (s : ℝ) (hs : 0 < s) (hsr : s < b.radius) :
    ∃ C : ℝ, ∀ᶠ i in b.filter, ∀ x ∈ region b.punctured s, ‖f i x‖ ≤ C :=
  h.bound_of_wjet hb.bounded s hs hsr fun L _ =>
    InteriorLpBound.sup (hb.bootstrap L) s hs hsr (hb.cont_norm ((PolynomialOrder.covariantJetFamily L).sec hb.valid))

/-- Each weighted field has covariant jets of all orders interior bounded,
uniformly in the family (for each word separately). -/
theorem PolynomialOrder.boundedJet (h : b.PolynomialOrder τ n f) (hb : b.BootstrapHypotheses e c)
    (s : ℝ) (hs : 0 < s) (hsr : s < b.radius) :
    BoundedCovariantJets b.filter b.bundle b.connection τ f (region b.punctured s) := by
  intro L
  exact (h.covariantJet hb.valid hb.grad L).bounded hb s hs hsr

theorem BootstrapHypotheses.boundedCurv (hb : b.BootstrapHypotheses e c)
    (s : ℝ) (hs : 0 < s) (hsr : s < b.radius) :
    CurvatureBounds b.filter b.bundle b.connection (region b.punctured s) :=
  fun k j => (hb.curvature k j).boundedJet hb s hs hsr

end Yamabe.Uhlenbeck.Estimates.BootstrapData

end

end

end OAI
