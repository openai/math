module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Horizontal
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.BettiCompatibility
import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix
import OAI.NumberTheory.Transcendence.MumfordTate.M.RHMatrix
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The complex chart criterion

A meromorphic section satisfying the pointwise rational Betti
test is necessarily locally a constant Betti vector, so solves
the horizontal equation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open Filter Matrix Polynomial Groups
open scoped Topology Kronecker

lemma punctured_eval_ne {K : Type} [Field K] {D : K[X]}
    (h : D ≠ 0) (σ : K →+* ℂ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), D.eval₂ σ z ≠ 0 := by
  simp_rw [← eval_map]
  exact nhdsNE_le_cofinite _ (finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := σ) h)).compl_mem_cofinite

lemma open_eval_ne {K : Type} [Field K] (D : K[X]) (σ : K →+* ℂ) :
    IsOpen {z | D.eval₂ σ z ≠ 0} := by
  simp_rw [← eval_map]
  exact isOpen_ne_fun (D.map σ).continuous continuous_const

/-- Countable near-range implies constancy. -/
lemma constancy {z : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z)
    {S T : Set ℂ} (hs : S.Countable) (ht : T.Countable)
    (h : ∀ᶠ w in 𝓝 z, w ∉ T → f w ∈ S) :
    ∀ᶠ w in 𝓝 z, f w = f z := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (h.and hf.eventually_analyticAt)
  have hc := (convex_ball z r).isPreconnected.image f
    (fun w hw => (h hw).2.continuousAt.continuousWithinAt)
  have hh : f '' Metric.ball z r ⊆ S ∪ f '' T := by
    rintro _ ⟨w, hw, rfl⟩
    by_cases wt : w ∈ T
    · exact .inr ⟨w, wt, rfl⟩
    · exact .inl ((h hw).1 wt)
  have eq := (hs.union (ht.image f)).isTotallyDisconnected _ hh hc
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  exact eq ⟨w, hw, rfl⟩ ⟨z, Metric.mem_ball_self hr, rfl⟩

local notation "ι" => algebraMap ℚ ℂ

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {P : Pack n} {Q : Pack m} {L : Law n} {M : Law m}
  {σ : qbar →+* ℂ} {z : ℂ} {f : ℂ → GL n ℂ} {g : ℂ → GL m ℂ}

lemma sameBetti_local {g : ℂ → GL n ℂ}
    (hf : ∀ j k, AnalyticAt ℂ (fun w => (f w).val j k) z)
    (hg : ∀ j k, AnalyticAt ℂ (fun w => (g w).val j k) z)
    {T : Set ℂ} (ht : T.Countable)
    (h : ∀ᶠ w in 𝓝 z, w ∉ T → SameBetti (f w) (g w)) :
    ∃ W : GL n ℚ, ∀ᶠ w in 𝓝 z,
      g w = f w * GeneralLinearGroup.map ι W := by
  let d (w) := (f w)⁻¹ * g w
  have hc (j k) : ∀ᶠ w in 𝓝 z, (d w).val j k = (d z).val j k := by
    refine constancy (analyticAt_matrix_mul _ _ (analyticAt_GL_inv _ hf) hg j k)
      (Set.countable_range ι) ht ?_
    filter_upwards [h] with w hw
    intro wt
    obtain ⟨W, e⟩ := hw wt
    refine ⟨W.val j k, ?_⟩
    dsimp only [d]
    rw [e, inv_mul_cancel_left]
    rfl
  have hc' : ∀ᶠ w in 𝓝 z, d w = d z := by
    filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr (hc j))] with w hw
    ext; exact hw _ _
  obtain ⟨w, ⟨hw, hw'⟩, wt⟩ := mem_closure_iff_nhds.mp (ht.dense_compl ℝ z) _ (h.and hc')
  obtain ⟨W, e⟩ := hw wt
  exact ⟨W, hc'.mono fun _ hv => inv_mul_eq_iff_eq_mul.mp
    ((hv.trans hw'.symm).trans (inv_mul_eq_iff_eq_mul.mpr e))⟩

def RatSpan (p : GL n ℂ) (x : n → ℂ) : Prop :=
  ∃ b : n → ℚ, x = p.val *ᵥ (ι ∘ b)

namespace RatSpan

variable {p p' : GL n ℂ} {x : n → ℂ}

lemma mulVec (hx : RatSpan p x) {q : GL m ℂ} {A : Matrix m n ℂ} {B : Matrix m n ℚ}
    (e : A * p.val = q.val * B.map ι) : RatSpan q (A *ᵥ x) := by
  obtain ⟨b, rfl⟩ := hx
  refine ⟨B *ᵥ b, ?_⟩
  rw [mulVec_mulVec, e, ← mulVec_mulVec]
  exact congrArg _ (funext (RingHom.map_mulVec ι B b)).symm

lemma shift (hx : RatSpan p x) (h : SameBetti p p') : RatSpan p' x := by
  obtain ⟨B, e⟩ := h.symm.exists_matrix
  rw [← Matrix.one_mul p.val] at e
  simpa using hx.mulVec e

lemma iff : RatSpan p x ↔ ∃ b : n → ℚ, (p⁻¹).val *ᵥ x = ι ∘ b := by
  unfold RatSpan
  refine exists_congr fun b => ⟨fun e => ?_, fun e => ?_⟩
  · simp [e]
  · rw [← e]; simp

lemma fixed {v : ℂ → n → ℂ}
    (hv : ∀ j, AnalyticAt ℂ (fun w => v w j) z)
    (hf : ∀ j k, AnalyticAt ℂ (fun w => (f w).val j k) z)
    (h : ∀ᶠ w in 𝓝 z, RatSpan (f w) (v w)) :
    ∃ b : n → ℚ, ∀ᶠ w in 𝓝 z, v w = (f w).val *ᵥ (ι ∘ b) := by
  let d (w) := ((f w)⁻¹).val *ᵥ v w
  have hc (j) : ∀ᶠ w in 𝓝 z, d w j = d z j := by
    refine constancy ?_ (Set.countable_range ι) Set.countable_empty ?_
    · exact Finset.analyticAt_fun_sum _ fun k _ =>
        (analyticAt_GL_inv _ hf j k).mul (hv k)
    · filter_upwards [h] with w hw
      obtain ⟨b, e⟩ := iff.mp hw
      exact fun _ => ⟨b j, congrFun e.symm j⟩
  obtain ⟨b, he⟩ := iff.mp h.self_of_nhds
  refine ⟨b, ?_⟩
  filter_upwards [eventually_all.mpr hc] with w hw
  rw [← he, ← show _ = ((f z)⁻¹).val *ᵥ v z from funext hw]
  simp [d]

end RatSpan

variable {p : ℕ} [Fact p.Prime] {i : qbar →+* PadicAlgCl p}

lemma punctured_often {e : ℂ → Prop} (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), e w) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ᶠ x in 𝓝 w, e x := by
  filter_upwards [eventually_eventually_nhdsWithin.mpr h, self_mem_nhdsWithin] with w hw hw'
  rwa [isOpen_compl_singleton.nhdsWithin_eq hw'] at hw

lemma fractions_analytic {x : PadicAlgCl p} {g} (h : FracVal i x g) (σ : qbar →+* ℂ) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ (g σ) w := by
  obtain ⟨d, hd, a, ha, _, e⟩ := h
  filter_upwards [punctured_often (e σ), hd.eventually_ne σ,
    mem_nhdsWithin_of_mem_nhds (ha.analyticAt σ).eventually_analyticAt,
    mem_nhdsWithin_of_mem_nhds (hd.1.analyticAt σ).eventually_analyticAt]
    with w ew ne hw hw'
  exact (hw.div hw' ne).congr (EventuallyEq.symm ew)

namespace Law

lemma Accepts.punctured (h : L.Accepts P) (σ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.ordinary σ z :=
  punctured_eval_ne h.1 σ

lemma Accepts.betti (h : L.Accepts P) {v x} (hx : Fractions i x v) :
    BettiGerm P v ↔ L.Betti P v := by
  change (∀ σ, ∀ᶠ z in _, RatSpan (P σ z) (v σ z)) ↔ _
  constructor
  · intro hb σ
    filter_upwards [punctured_often (hb σ), h.punctured σ,
      eventually_all.mpr (fun j => fractions_analytic (hx j) σ)] with z hz ho ha
    refine ⟨ho, fun f hf => RatSpan.fixed ha hf.analytic ?_⟩
    filter_upwards [hz, hf.comparison] with w hw hw' using hw.shift hw'
  · intro hb σ
    filter_upwards [hb σ] with z hz
    obtain ⟨f, hf⟩ := h.2 σ z hz.1
    obtain ⟨b, e⟩ := hz.2 f hf
    exact RatSpan.shift ⟨b, e.self_of_nhds⟩ hf.comparison.self_of_nhds.symm

lemma Chart.compatible {g : ℂ → GL n ℂ} (h : L.Chart P σ z f)
    (k : L.Chart P σ z g) :
    ∃ W : GL n ℚ, ∀ᶠ w in 𝓝 z, g w = f w * GeneralLinearGroup.map ι W := by
  apply sameBetti_local h.analytic k.analytic Set.countable_empty
  filter_upwards [h.comparison, k.comparison] with w hw hw' using fun _ => hw.symm.trans hw'

lemma Chart.eventually (h : L.Chart P σ z f) :
    ∀ᶠ w in 𝓝 z, L.Chart P σ w f := by
  filter_upwards [(open_eval_ne _ _).mem_nhds h.ordinary,
    eventually_all.mpr (fun j => eventually_all.mpr
      (fun k => (h.analytic j k).eventually_analyticAt)),
    eventually_eventually_nhds.mpr h.solves, eventually_eventually_nhds.mpr h.comparison]
    with w ho ha hs hc using ⟨ho, ha, hs, hc⟩

/-! ## Operations -/

def matrix (L : Law n) (σ : qbar →+* ℂ) (z : ℂ) : Matrix n n ℂ :=
  (L.d.eval₂ σ z)⁻¹ • L.N.map (eval₂RingHom σ z)

omit [DecidableEq n] [Fintype n] in
lemma denom_matrix (h : L.ordinary σ z) :
    L.d.eval₂ σ z • L.matrix σ z = L.N.map (eval₂RingHom σ z) :=
  smul_inv_smul₀ h _

omit [DecidableEq n] in
/-- The normalized RHS solves the cleared equation. -/
lemma matrix_neg_eq (h : L.ordinary σ z) (F : Matrix n n ℂ) (j k : n) (a : ℂ) :
    a = (-(L.matrix σ z * F)) j k ↔
      L.d.eval₂ σ z * a + ∑ l, (L.N j l).eval₂ σ z * F l k = 0 := by
  change _ ↔ _ + (L.N.map (eval₂RingHom σ z) * F) j k = 0
  rw [← denom_matrix h, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, ← mul_add,
    mul_eq_zero, or_iff_right h, add_eq_zero_iff_eq_neg]
  rfl

def Solves (L : Law n) (σ : qbar →+* ℂ) (z : ℂ) (f : ℂ → GL n ℂ) : Prop :=
  ∀ j k, HasDerivAt (fun w => (f w).val j k)
    ((-(L.matrix σ z * (f z).val)) j k) z

lemma Chart.derivative (h : L.Chart P σ z f) : L.Solves σ z f := by
  intro j k
  rw [← (matrix_neg_eq h.ordinary _ _ _ _).mpr (h.solves.self_of_nhds j k)]
  exact (h.analytic j k).differentiableAt.hasDerivAt

lemma chart (h : L.ordinary σ z)
    (he : ∀ᶠ w in 𝓝 z, SameBetti (P σ w) (f w))
    (hd : ∀ᶠ w in 𝓝 z, L.Solves σ w f) :
    L.Chart P σ z f := by
  refine ⟨h, fun j k => ?_, ?_, he⟩
  · exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (hd.mono fun _ hw => (hw j k).differentiableAt)
  · filter_upwards [hd, (open_eval_ne _ _).mem_nhds h] with w hw ho
    exact fun j k => (matrix_neg_eq ho _ _ _ _).mp (hw j k).deriv

section
omit [Fintype n] [Fintype m]

omit [DecidableEq n] [DecidableEq m] in
lemma sum_ordinary : (L.sum M).ordinary σ z ↔ L.ordinary σ z ∧ M.ordinary σ z := by
  simp [ordinary, sum]

lemma tensor_ordinary : (L.tensor M).ordinary σ z ↔ L.ordinary σ z ∧ M.ordinary σ z :=
  sum_ordinary

omit [DecidableEq n] in
lemma dual_matrix : L.dual.matrix σ z = - (L.matrix σ z)ᵀ := by
  ext
  simp [matrix, dual]

omit [DecidableEq n] [DecidableEq m] in
lemma sum_matrix (h : L.ordinary σ z) (k : M.ordinary σ z) :
    (L.sum M).matrix σ z = fromBlocks (L.matrix σ z) 0 0 (M.matrix σ z) := by
  unfold ordinary at *
  ext (i|i) (j|j) <;> simp [matrix, sum]
  all_goals field_simp

lemma tensor_matrix (h : L.ordinary σ z) (k : M.ordinary σ z) :
    (L.tensor M).matrix σ z =
      L.matrix σ z ⊗ₖ 1 + 1 ⊗ₖ M.matrix σ z := by
  unfold ordinary at *
  ext ⟨i,j⟩ ⟨a,b⟩
  simp [matrix, tensor, one_apply]
  split_ifs <;> simp <;> field_simp

end

lemma Solves.sum (ho : L.ordinary σ z) (ko : M.ordinary σ z)
    (hf : L.Solves σ z f) (hg : M.Solves σ z g) :
    (L.sum M).Solves σ z (fun w => glSum (f w, g w)) := by
  intro i j
  rw [sum_matrix ho ko, glSum_val, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  cases i <;> cases j
  · exact hf _ _
  · simpa using hasDerivAt_const z (0 : ℂ)
  · simpa using hasDerivAt_const z (0 : ℂ)
  · exact hg _ _

lemma Solves.tensor (ho : L.ordinary σ z) (ko : M.ordinary σ z)
    (hf : L.Solves σ z f) (hg : M.Solves σ z g) :
    (L.tensor M).Solves σ z (fun w => glTens (f w, g w)) := by
  rintro ⟨i,j⟩ ⟨a,b⟩
  rw [tensor_matrix ho ko, glTens_val, add_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  simpa [add_comm] using! (hf i a).mul (hg j b)

open MumfordTate.M.RH in
lemma Solves.dual (hf : L.Solves σ z f) :
    L.dual.Solves σ z (fun w => glDual (f w)) := by
  intro j k
  rw [dual_matrix, glDual_val, Matrix.neg_mul, neg_neg, ← transpose_mul]
  exact matrix_hasDerivAt.mp (deriv_GL_inv_of_ode f (matrix_hasDerivAt.mpr hf)) k j

lemma Chart.sum (h : L.Chart P σ z f) (k : M.Chart Q σ z g) :
    (L.sum M).Chart (P.sum Q) σ z (fun w => glSum (f w, g w)) :=
  chart (sum_ordinary.mpr ⟨h.ordinary, k.ordinary⟩)
    ((h.comparison.and k.comparison).mono (fun _ hw => hw.1.sum hw.2))
    ((h.eventually.and k.eventually).mono fun _ hw =>
      hw.1.derivative.sum hw.1.ordinary hw.2.ordinary hw.2.derivative)

lemma Accepts.sum (h : L.Accepts P) (k : M.Accepts Q) :
    (L.sum M).Accepts (P.sum Q) := by
  refine ⟨mul_ne_zero h.1 k.1, fun σ z hz => ?_⟩
  obtain ⟨hz, hz'⟩ := sum_ordinary.mp hz
  obtain ⟨f, hf⟩ := h.2 _ _ hz
  obtain ⟨g, hg⟩ := k.2 _ _ hz'
  exact ⟨_, hf.sum hg⟩

lemma Chart.tensor (h : L.Chart P σ z f) (k : M.Chart Q σ z g) :
    (L.tensor M).Chart (P.kronecker Q) σ z (fun w => glTens (f w, g w)) :=
  chart (tensor_ordinary.mpr ⟨h.ordinary, k.ordinary⟩)
    ((h.comparison.and k.comparison).mono (fun _ hw => hw.1.tens hw.2))
    ((h.eventually.and k.eventually).mono fun _ hw =>
      hw.1.derivative.tensor hw.1.ordinary hw.2.ordinary hw.2.derivative)

lemma Accepts.tensor (h : L.Accepts P) (k : M.Accepts Q) :
    (L.tensor M).Accepts (P.kronecker Q) := by
  refine ⟨mul_ne_zero h.1 k.1, fun σ z hz => ?_⟩
  obtain ⟨hz, hz'⟩ := tensor_ordinary.mp hz
  obtain ⟨f, hf⟩ := h.2 _ _ hz
  obtain ⟨g, hg⟩ := k.2 _ _ hz'
  exact ⟨_, hf.tensor hg⟩

lemma Chart.dual (h : L.Chart P σ z f) :
    L.dual.Chart P.dual σ z (fun w => glDual (f w)) :=
  chart h.ordinary (h.comparison.mono fun _ hw => hw.dual)
    (h.eventually.mono fun _ hw => hw.derivative.dual)

lemma Accepts.dual (h : L.Accepts P) : L.dual.Accepts P.dual := by
  refine ⟨h.1, fun σ z hz => ?_⟩
  obtain ⟨f, hf⟩ := h.2 _ _ hz
  exact ⟨_, hf.dual⟩

/-! ## Betti implies horizontal -/

/-- A constant linear combination of solution columns satisfies the equation. -/
lemma Chart.solution (h : L.Chart P σ z f)
    {v : ℂ → n → ℂ} (b : n → ℂ)
    (e : ∀ᶠ w in 𝓝 z, v w = (f w).val *ᵥ b) (j : n) :
    L.d.eval₂ σ z * deriv (fun w => v w j) z +
      ∑ k, (L.N j k).eval₂ σ z * v z k = 0 := by
  have dv : HasDerivAt (fun w => v w j) (((-(L.matrix σ z * (f z).val)) *ᵥ b) j) z :=
    (HasDerivAt.fun_sum (u := Finset.univ)
      (fun k _ => (h.derivative j k).mul_const (b k))).congr_of_eventuallyEq
        (e.mono fun _ hw => congrFun hw j)
  rw [dv.deriv, neg_mulVec, ← mulVec_mulVec, ← e.self_of_nhds]
  change _ + (L.N.map (eval₂RingHom σ z) *ᵥ v z) j = 0
  rw [← denom_matrix h.ordinary, smul_mulVec]
  simp

end Law

/-- Formal and analytic. -/
private def Tie (σ : qbar →+* ℂ) (a : PowerSeries qbar) (f : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ taylorSeries 0 f = PowerSeries.map σ a

namespace Tie

section
variable {a b : PowerSeries qbar} {f g : ℂ → ℂ}

private lemma iff (h : Tie σ a f) (k : Tie σ b g) :
    a = b ↔ ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
  rw [← (PowerSeries.map_injective _ σ.injective).eq_iff, ← h.2, ← k.2,
    taylorSeries_eq_iff h.1 k.1]
  exact ⟨fun e => e.filter_mono nhdsWithin_le_nhds,
    fun e => (h.1.frequently_eq_iff_eventually_eq k.1).mp e.frequently⟩

private lemma add (h : Tie σ a f) (k : Tie σ b g) :
    Tie σ (a + b) (f + g) :=
  ⟨h.1.add k.1, by rw [taylorSeries_add h.1 k.1, h.2, k.2, map_add]⟩

private lemma sub (h : Tie σ a f) (k : Tie σ b g) :
    Tie σ (a - b) (f - g) :=
  ⟨h.1.sub k.1, by rw [taylorSeries_sub h.1 k.1, h.2, k.2, map_sub]⟩

private lemma mul (h : Tie σ a f) (k : Tie σ b g) :
    Tie σ (a * b) (f * g) :=
  ⟨h.1.mul k.1, by rw [taylorSeries_mul h.1 k.1, h.2, k.2, map_mul]⟩

private lemma derive (h : Tie σ a f) :
    Tie σ (PowerSeries.derivative a) (deriv f) := by
  refine ⟨h.1.deriv, ?_⟩
  rw [taylorSeries_deriv, h.2]
  ext
  simp [PowerSeries.coeff_derivative]

end

omit [DecidableEq n] in
private lemma sum {a : n → PowerSeries qbar} {f : n → ℂ → ℂ}
    (h : ∀ j, Tie σ (a j) (f j)) :
    Tie σ (∑ j, a j) (∑ j, f j) := by
  refine ⟨Finset.analyticAt_sum _ fun j _ => (h j).1, ?_⟩
  rw [taylorSeries_sum (fun j _ => (h j).1), map_sum]
  exact Finset.sum_congr rfl fun j _ => (h j).2

variable (σ)

private lemma zero : Tie σ 0 0 := ⟨analyticAt_const, by simp⟩

private lemma series {a : PowerSeries qbar} (h : Strict i a) :
    Tie σ a (sval σ a) := ⟨h.analyticAt σ, h.taylor σ⟩

private lemma polynomial (i : qbar →+* PadicAlgCl p) (a : qbar[X]) :
    Tie σ a (fun z => a.eval₂ σ z) := by
  simpa only [← sval_poly] using series σ (Strict.polynomial i a)

end Tie

lemma identity : Identity := by
  intro p _ i a b d e ha hb hd he hd' he' σ
  rw [((Tie.series σ ha).mul (Tie.series σ he)).iff
    ((Tie.series σ hb).mul (Tie.series σ hd))]
  apply eventually_congr
  filter_upwards [hd.eventually_ne hd' σ, he.eventually_ne he' σ] with w hw hw'
  exact (div_eq_div_iff hw hw').symm

namespace Law

lemma Accepts.horizontal (h : L.Accepts P) {d : PowerSeries qbar} {a : n → PowerSeries qbar}
    (hd : Strict i d) (ha : ∀ j, Strict i (a j)) (hd' : sval i d 1 ≠ 0)
    (hb : L.Betti P (fun σ z j => sval σ (a j) z / sval σ d z)) :
    L.Horizontal d a := by
  intro j
  let σ := algebraMap qbar ℂ
  have s := Tie.series σ hd
  have t := Tie.series σ (ha j)
  rw [(((Tie.polynomial σ i L.d).mul ((t.derive.mul s).sub (t.mul s.derive))).add
    (Tie.sum (fun k => ((Tie.polynomial σ i (L.N j k)).mul (Tie.series σ (ha k))).mul s))).iff
    (Tie.zero σ)]
  filter_upwards [hb σ, hd.eventually_ne (ne_zero_of_sval _ hd') σ,
    mem_nhdsWithin_of_mem_nhds s.1.eventually_analyticAt,
    mem_nhdsWithin_of_mem_nhds t.1.eventually_analyticAt] with w hw ne sw tw
  obtain ⟨f, hf⟩ := h.2 σ w hw.1
  obtain ⟨b, he⟩ := hw.2 f hf
  have eq := hf.solution _ he j
  rw [deriv_fun_div tw.differentiableAt sw.differentiableAt ne] at eq
  simp_rw [← mul_div_assoc, ← Finset.sum_div] at eq
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Finset.sum_apply, ← Finset.sum_mul,
    Pi.zero_apply]
  linear_combination (norm := (field_simp; ring)) (sval σ d w)^2 * eq

lemma Accepts.iff (h : L.Accepts P) (x : n → PadicAlgCl p) :
    IsGen i P x ↔ L.Direct i P x := by
  have he {d : PowerSeries qbar} {a : n → PowerSeries qbar}
      (hd : Strict i d) (ha : ∀ j, Strict i (a j)) (hd' : sval i d 1 ≠ 0)
      (hx : ∀ j, x j = sval i (a j) 1 / sval i d 1) :
      Fractions i x (fun σ z j => sval σ (a j) z / sval σ d z) :=
    fun j => ⟨d, ⟨hd, hd'⟩, a j, ha j, hx j, fun _ => Eventually.of_forall fun _ => rfl⟩
  constructor
  · rintro ⟨d, a, hd, ha, hd', hx, hb⟩
    have hb' := (h.betti (he hd ha hd' hx)).mp hb
    exact ⟨d, a, hd, ha, hd', hx, h.horizontal hd ha hd' hb', hb'⟩
  · rintro ⟨d, a, hd, ha, hd', hx, _, hb⟩
    exact ⟨d, a, hd, ha, hd', hx, (h.betti (he hd ha hd' hx)).mpr hb⟩

lemma correct (h : L.Accepts P) : L.Correct P where
  chart := Chart.eventually
  compatible := Chart.compatible
  punctured := h.punctured
  betti _ _ _ := h.betti
  horizontal _ _ _ := h.horizontal
  iff _ := h.iff
  dual := h.dual
  dual_chart := Chart.dual
  combine _ _ k := ⟨h.sum k, h.tensor k, fun _ _ _ _ a b => ⟨a.sum b, a.tensor b⟩⟩

end Law

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin
