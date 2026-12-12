module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.RHMatrix
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Solutions of log systems give PV algebras

Suppose A is a multivalued fundamental matrix on a punctured plane, for
an ODE over ℚ with log poles at the finite punctures. Suppose a change
of gauge over the coordinate ring leads to a log pole at infinity.
Then the normalized matrix at basepoint (and inverse) belongs to a PV
algebra in our sense: growth controlled, derivative closure, rationality
at basepoint.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Matrix
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

open Curves GeneralLinearGroup

variable {B : L.Base} {m n : Type*}

/-- Evaluated connection matrix (or residue, if using d'). -/
def conn (d : ℚ[X]) (M : Matrix m n ℚ[X]) (z : ℂ) : Matrix m n ℂ :=
  (evQ z d)⁻¹ • M.map (evQ z)

abbrev Route.conn (r : Route B) (M : Matrix m n ℚ[X]) :=
  RH.conn B.line.d M r.z

variable [Fintype n] [DecidableEq n]

/-- Fundamental matrix, in affine chart. -/
def Solution (M : Matrix n n ℚ[X]) (A : Route B → GL n ℂ) : Prop :=
  HasD (fun r => (A r).val) (fun r => -(r.conn M * (A r).val))

/-- ODE in a parametrization (e.g., reciprocal chart). -/
def SolutionOn (g : ℂ → ℂ) (d : ℚ[X]) (M : Matrix n n ℚ[X]) (A : Route B → GL n ℂ) : Prop :=
  ∀ (r : Route B) (z : ℂ), r.z = g z →
    HasDerivAt (fun w => (A (r.near (g w))).val) (-(conn d M z * (A r).val)) z

/-- There is an inverse-chart gauge solving an ODE also regular singular at ∞. -/
def RegInfinity (A : Route B → GL n ℂ) : Prop :=
  ∃ (d : ℚ[X]) (M : Matrix n n ℚ[X]) (Y : Route B → GL n ℂ)
    (T : GL n B.line.R), d.Separable ∧ evQ 0 d = 0 ∧
      SolutionOn (·⁻¹) d M Y ∧ (∀ r, A r = GeneralLinearGroup.map r.evR T * Y r)

/-- Normalized at basepoint. -/
def fundamental (A : Route B → GL n ℂ) (r : Route B) : GL n ℂ :=
  A r * (A .base)⁻¹

@[simp]
lemma fundamental_base (A : Route B → GL n ℂ) : fundamental A .base = 1 :=
  mul_inv_cancel _

open scoped Matrix.Norms.Operator

variable {M : Matrix n n ℚ[X]} {A : Route B → GL n ℂ}

theorem Solution.hasD (h : Solution M A) :
    HasD (fun r => (A r).val) (fun r => -(r.conn M * (A r).val)) := h

theorem Solution.on (h : Solution M A) : SolutionOn id B.line.d M A := by
  rintro r _ rfl
  exact h r

theorem Solution.inv (h : Solution M A) :
    HasD (fun r => (A r)⁻¹.val) (fun r => (A r)⁻¹.val * r.conn M) := by
  intro r
  have k := deriv_GL_inv_of_ode (fun w => A (r.near w))
    (a := r.z) (M := r.conn M) (by rw [r.near_self]; exact h r)
  rwa [r.near_self] at k

theorem Solution.post (h : Solution M A) (U : GL n ℂ) :
    Solution M (fun r => A r * U) :=
  (h.hasD.mul_const U.val).congr_deriv fun r => by
    rw [Matrix.neg_mul, Matrix.mul_assoc]; rfl

theorem Solution.fundamental (h : Solution M A) : Solution M (fundamental A) :=
  h.post _

section growth

/-- Both directions moderate. -/
structure ModerateGL (f : ℂ → GL n ℂ) (a : ℂ) : Prop where
  val (i j) : Moderate (fun z => (f z).val i j) a
  inv (i j) : Moderate (fun z => (f z)⁻¹.val i j) a

variable {a : ℂ}

theorem ModerateGL.const (U : GL n ℂ) : ModerateGL (fun _ => U) a :=
  ⟨fun _ _ => .const _, fun _ _ => .const _⟩

theorem ModerateGL.mul {f g : ℂ → GL n ℂ}
    (hf : ModerateGL f a) (hg : ModerateGL g a) :
    ModerateGL (fun z => f z * g z) a where
  val i j := Moderate.sum fun k _ => (hf.val i k).mul (hg.val k j)
  inv i j := by
    simp_rw [_root_.mul_inv_rev]
    exact Moderate.sum fun k _ => (hg.inv i k).mul (hf.inv k j)

open scoped NNReal in
private lemma entry_le (Y : Matrix n n ℂ) (i j : n) :
    ‖Y i j‖ ≤ ‖Y‖ := by
  change ‖Y i j‖₊ ≤ ‖Y‖₊
  rw [linfty_opNNNorm_def]
  apply Finset.le_sup_of_le (Finset.mem_univ i)
  exact Finset.single_le_sum (fun k _ => (show 0 ≤ ‖Y i k‖₊ from bot_le)) (Finset.mem_univ j)

theorem ModerateGL.of_prod {f : ℂ → GL n ℂ}
    (hf : Moderate (fun z => ((f z).val, (f z)⁻¹.val)) a) : ModerateGL f a where
  val i j := hf.of_isBigO (Asymptotics.isBigO_of_le _ fun z =>
    (entry_le _ i j).trans (norm_fst_le ((f z).val,(f z)⁻¹.val)))
  inv i j := hf.of_isBigO (Asymptotics.isBigO_of_le _ fun z =>
    (entry_le _ i j).trans (norm_snd_le ((f z).val,(f z)⁻¹.val)))

variable {g : ℂ → ℂ} {d : ℚ[X]}

omit [Fintype n] [DecidableEq n] in
lemma tendsto_conn (hd : d.Separable) (ha : evQ a d = 0) (M : Matrix n n ℚ[X]) :
    Tendsto (fun z => (z - a) • conn d M z) (𝓝[≠] a)
      (𝓝 (conn (derivative d) M a)) := by
  have h : Tendsto (slope (fun z => evQ z d) a) (𝓝[≠] a) (𝓝 (evQ a (derivative d))) :=
    hasDerivAt_iff_tendsto_slope.mp (d.hasDerivAt_aeval _)
  have hc : ContinuousAt (fun z => M.map (evQ z)) a :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
      ((M i j).hasDerivAt_aeval _).continuousAt
  refine ((h.inv₀ (hd.aeval_derivative_ne_zero ha)).smul
    (hc.tendsto.mono_left nhdsWithin_le_nhds)).congr (fun z => ?_)
  rw [slope_def_module, ha, sub_zero, smul_eq_mul, mul_inv, inv_inv, mul_smul]
  rfl

theorem SolutionOn.growth (h : SolutionOn g d M A)
    (hd : d.Separable) (ha : evQ a d = 0)
    (hg : ∀ᶠ z in 𝓝[≠] a, ContinuousAt g z ∧ g z ∈ B.plane) :
    ∃ s : ℂ → Route B, (∀ᶠ z in 𝓝[≠] a, (s z).z = g z) ∧
      ModerateGL (fun z => A (s z)) a := by
  obtain ⟨K,hK⟩ := exists_gt ‖conn (derivative d) M a‖
  let y (z) := toU B.poles (g z)
  let f (z) (p : πpath B.anchor (y z)) :=
    ((A ⟨_,p⟩).val,(A ⟨_,p⟩)⁻¹.val)
  refine (moderate_branch (a := a) (f := f) (K := K) ?_).elim fun p hp =>
    ⟨fun z => ⟨_, p z⟩, hg.mono fun _ hz => coe_toU hz.2, .of_prod hp⟩
  filter_upwards [hg, (tendsto_conn hd ha M).norm.eventually (gt_mem_nhds hK)]
    with z hz hKz
  have hzz : (y z : ℂ) = g z := coe_toU hz.2
  have ht := tendsto_toU (y z)
  rw [hzz] at ht
  refine ⟨ht.comp hz.1, fun p => ?_⟩
  let r : Route B := ⟨_, p⟩
  have hz' : r.z = g z := hzz
  have k := h r z hz'
  have hr : r.near (g z) = r := by rw [← hz', r.near_self]
  have k' := deriv_GL_inv_of_ode (fun w => A (r.near (g w)))
    (M := conn d M z) (a := z) (by rw [hr]; exact k)
  rw [hr] at k'
  refine ⟨_, k.prodMk k', ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_of_lt hKz) (norm_nonneg _))
  rw [← norm_smul, Prod.norm_def]
  apply max_le
  · change ‖_ • -(_ * _)‖ ≤ _
    rw [smul_neg, norm_neg, ← Matrix.smul_mul]
    exact (norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (f z p)) (norm_nonneg _))
  · change ‖_ • (_ * _)‖ ≤ _
    rw [← Matrix.mul_smul, mul_comm]
    exact (norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right (norm_snd_le (f z p)) (norm_nonneg _))

theorem Solution.growth (h : Solution M A) (ha : a ∈ B.poles) :
    ∃ s : ℂ → Route B, (∀ᶠ z in 𝓝[≠] a, (s z).z = z) ∧
      ModerateGL (fun z => A (s z)) a :=
  h.on.growth B.sep ((pole_iff _).mp ha)
    (((cofinite_plane B).filter_mono (nhdsNE_le_cofinite _)).mono
      fun _ hz => ⟨continuousAt_id, hz⟩)

theorem RegInfinity.growth (h : RegInfinity A) :
    ∃ s : ℂ → Route B, (∀ᶠ z in 𝓝[≠] (0 : ℂ), (s z).z = z⁻¹) ∧
      ModerateGL (fun z => A (s z)) 0 := by
  obtain ⟨d, M, Y, T, hd, h0, hy, ht⟩ := h
  obtain ⟨s, he, hs⟩ := hy.growth hd h0 (by
    filter_upwards [self_mem_nhdsWithin,
      (inv_injective.tendsto_cofinite.eventually (cofinite_plane B)).filter_mono
        (nhdsNE_le_cofinite _)] with z hz hz'
    exact ⟨continuousAt_inv₀ hz, hz'⟩)
  have hm : MeromorphicAt (fun z => (s z).z) 0 :=
    (MeromorphicAt.id _).inv.congr (he.mono fun _ hz => hz.symm)
  refine ⟨s, he, ?_⟩
  simp_rw [ht]
  exact ModerateGL.mul
    ⟨fun i j => .of_meromorphicAt (meromorphic_evR hm (T.val i j)),
     fun i j => .of_meromorphicAt (meromorphic_evR hm (T⁻¹.val i j))⟩ hs

end growth

/-- Entries in S after normalization at basepoint, including inverse. -/
structure FundamentalIn (S : Subalgebra ℚ (Route B → ℂ))
    (A : Route B → GL n ℂ) : Prop where
  val : MatIn S (fun r => (fundamental A r).val)
  inv : MatIn S (fun r => (fundamental A r)⁻¹.val)

/-- Existence of a PV algebra. -/
theorem exists_pv (h : Solution M A) (hI : RegInfinity A) :
    ∃ S : Subalgebra ℚ (Route B → ℂ), PV S ∧ FundamentalIn S A := by
  let v := Set.range (fun i : n × n => fun r => (fundamental A r).val i.1 i.2) ∪
           Set.range (fun i : n × n => fun r => (fundamental A r)⁻¹.val i.1 i.2)
  have ff : FundamentalIn (generated v) A :=
    ⟨fun i j => generated.mem v (.inl ⟨(i,j), rfl⟩),
      fun i j => generated.mem v (.inr ⟨(i,j), rfl⟩)⟩
  have growth {a : ℂ} {s : ℂ → Route B}
      (hm : MeromorphicAt (fun z => (s z).z) a)
      (ha : ModerateGL (fun z => A (s z)) a) :
      ∀ f ∈ generated v, Moderate (fun z => f (s z)) a := by
    have hg : ModerateGL (fun z => fundamental A (s z)) a :=
      ha.mul (.const _)
    apply generated.growth _ hm
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact hg.val i.1 i.2
    exact hg.inv i.1 i.2
  refine ⟨generated v, ⟨generated.poly v, generated.rat v ?_, generated.diff v ?_, ?_, ?_⟩, ff⟩
  · rintro _ (⟨⟨i,j⟩,rfl⟩|⟨⟨i,j⟩,rfl⟩)
    all_goals
      exact ⟨(1 : Matrix n n ℚ) i j, by simp [Matrix.one_apply]⟩
  · have hc : MatIn (generated v) (fun r => r.conn M) :=
      MatIn.smul (generated.denom v)
        (show MatIn _ (fun r => M.map r.ev) from fun i j => generated.poly v (M i j))
    rintro _ (⟨⟨i,j⟩,rfl⟩|⟨⟨i,j⟩,rfl⟩)
    · exact ⟨_, (hc.mul ff.val).neg i j, HasD.matrix.mp h.fundamental.hasD i j⟩
    exact ⟨_, (ff.inv.mul hc) i j, HasD.matrix.mp h.fundamental.inv i j⟩
  · intro a ha
    obtain ⟨s, he, hs⟩ := h.growth ha
    exact ⟨s, he, growth ((MeromorphicAt.id _).congr
      (he.mono fun _ hz => hz.symm)) hs⟩
  · obtain ⟨s, he, hs⟩ := hI.growth
    exact ⟨s, he, growth ((MeromorphicAt.id _).inv.congr
      (he.mono fun _ hz => hz.symm)) hs⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH
