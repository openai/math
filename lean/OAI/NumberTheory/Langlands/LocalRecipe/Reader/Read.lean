module

public import OAI.NumberTheory.Langlands.LocalLaw
public import OAI.NumberTheory.Langlands.ULPlan.Fun
public import OAI.NumberTheory.Langlands.Length.LengthPrecomp
public import OAI.NumberTheory.Langlands.Length.Right

/-!
# Sampling a local limit

A `Reader` selects stage evaluations. We can sample simultaneously on all
objects, and even have a sampling *functor* into a scalar limit. We use this
also during construction of the law, to give lengths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalRecipe.Reader

open Filter MeasureTheory Depths
open scoped Ac Topology ENNReal

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]
variable {R : LocalRecipe U C} (A : R.Reader)

/-- The scalar companion of this reader. -/
@[instance_reducible]
def single : LocalRecipe A.v (fun j => C j.1) :=
  (R.pull A.v Sigma.fst).atPoint Sigma.snd


theorem single_mean (j) (X : C j.1) : A.single.mean j X = R.scale j.1 j.2 X :=
  atPoint_mean ..

theorem moderate (x : ∀ i, C i) (hx : R.Moderate x) :
    A.single.Moderate (fun j => x j.1) := by
  obtain ⟨⟨d,hd⟩,b,hb⟩ := hx
  refine ⟨⟨d,A.over.eventually hd⟩, ?_⟩
  rw [single, atPoint_budget]
  exact ⟨b,A.ae _ hb⟩

theorem tendsto_zero (x : ∀ i, C i) (h : Tendsto (fun i => R.mean i (x i)) U.f (𝓝 0)) :
    Tendsto (fun j => R.scale j.1 j.2 (x j.1)) A.v.f (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · exact fun a ha => Eventually.of_forall fun _ => ha.trans_le ((R.scale ..).nonneg _)
  intro ε hε
  apply A.sees (fun i e => R.scale i e (x i) < ε)
  simp only [not_lt]
  have hreal : Tendsto (fun i => (R.law i).real {e | ε ≤ R.scale i e (x i)}) U.f (𝓝 0) := by
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => (le_div_iff₀' hε).mpr
      (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => (R.scale ..).nonneg _)
        (R.integrable_scale i (x i)) ε)) ?_
    simpa only [zero_div, ← R.mean_apply] using h.div_const ε
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_zero]
    using ENNReal.tendsto_ofReal hreal


theorem ok (X : R.plan.Seq) : A.single.plan.ok (fun j => R.plan.eval j.1 X) :=
  A.moderate _ (R.plan.ok_eval X)

variable [Serre.Available.{max u v}]

@[instance_reducible]
def raw : AF R.plan.Seq A.single.cat :=
  A.single.plan.into _ A.ok

theorem raw_exact : A.raw.Exact :=
  A.single.plan.into_exact _ _ (Eventually.of_forall fun _ => R.plan.eval_exact _)

theorem tends (X : R.plan.Seq) :
    Tendsto (fun j => R.scale j.1 j.2 (R.plan.eval j.1 X)) A.v.f
      (𝓝 (len A.single.cat (A.raw X))) :=
  (A.single.transfers (A.raw X)).congr fun _ => A.single_mean ..

theorem inverts : A.raw.Inverts R.plan.negligible.Weak := by
  apply Serre.inverts A.raw_exact
  intro X h
  apply len_faithful A.single.cat
  refine tendsto_nhds_unique (A.tends X) (A.tendsto_zero _ ?_)
  have : len _ (R.plan.q X) = 0 :=
    (R.plan.len_eq _).trans ((congrArg ENNReal.toReal h).trans ENNReal.toReal_zero)
  exact this ▸ R.transfers (R.plan.q X)

/-- Sampling functor. -/
@[instance_reducible]
def sample : AF R.cat A.single.cat :=
  R.plan.desc A.raw A.inverts

theorem sample_exact : A.sample.Exact :=
  R.plan.desc_exact _ _ A.raw_exact

theorem sample_map (X Y : R.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    A.sample.map (R.plan.map X Y f) =
      A.single.plan.map (A.sample X) (A.sample Y) (fun j => f j.1) :=
  R.plan.desc_map _ A.inverts X Y f


theorem sample_sub (X : R.cat) (s : ∀ i, Sb (X.rep i)) :
    A.sample.sub (R.plan.sub X s) = A.single.plan.sub (A.sample X) (fun j => s j.1) :=
  ((R.plan.desc_sub _ A.inverts X s).trans (A.single.plan.into_sub _ A.ok _)).trans
    (A.single.plan.sub_congr (A.sample X) fun j => R.plan.eval_rawSub X s j.1)

theorem sample_tau (X : R.cat) (t : ℝ) : A.sample.map (tau t X) = tau t (A.sample X) :=
  A.sample_map _ _ _

/-- Length corresponding to this reader. -/
def length : Length R.cat ℝ := (len _).precomp A.sample_exact

theorem reads : A.Reads A.length :=
  fun X => A.tends (R.plan.repr X)

theorem tendsto_sb (X : R.cat) (s : ∀ i, Sb (X.rep i)) :
    Tendsto (fun j => (R.scale j.1 j.2).sb (s j.1)) A.v.f
      (𝓝 (A.length.sb (R.plan.sub X s))) := by
  rw [length, Length.precomp_sb, sample_sub]
  exact (A.single.transfers.sb (A.sample X) _).congr fun _ => A.single_mean ..

theorem tendsto_h (X : R.cat) (t : ℝ) :
    Tendsto (fun j => (R.scale j.1 j.2).h (X.rep j.1) (R.depth j.1 t)) A.v.f
      (𝓝 (A.length.h X t)) := by
  simp only [← Length.sb_tau_ker]
  rw [← R.map_tau, ← ULPlan.sub_ker]
  exact A.tendsto_sb X _


theorem bounded (X : R.cat) : ∃ b, ∀ A : R.Reader, ∀ t,
    A.length.h X t ≤ max t 0 * b := by
  obtain ⟨b,h⟩ := (R.rep_moderate X).2
  refine ⟨b, fun A t => le_of_tendsto (A.tendsto_h X t) ?_⟩
  filter_upwards [A.ae _ h] with j hj
  refine (R.scale_h_le j.1 j.2 _ _ hj).trans_eq ?_
  rw [R.depth_eq _ t, mul_div_cancel_left₀ _ (R.positive _).ne']

instance : A.length.DepthBounded where
  toBalanced := A.length.balanced_of_tau
  bound X := by obtain ⟨b,h⟩ := bounded X; exact ⟨b,h A⟩


theorem tendsto_sec (X : R.cat) (s t : ℝ) :
    Tendsto (fun j => (evlen j.2).sec (X.rep j.1) (R.depth j.1 s) (R.depth j.1 t))
      A.v.f (𝓝 (A.length.sec X s t)) := by
  refine (((A.tendsto_h X t).sub (A.tendsto_h X s)).div_const (t-s)).congr fun j => ?_
  let h := (evlen j.2).h (X.rep j.1)
  change (h _ / R.depth j.1 1 - h _ / R.depth j.1 1) / _ =
    (h _ - h _) / (R.depth j.1 t - R.depth j.1 s)
  rw [← sub_div, div_div, ← R.depth_sub, R.depth_eq _ (t-s)]

theorem tendsto_profile (X : R.cat) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun p => (evlen p.2.2).profile (X.rep p.2.1) (R.depth p.2.1 p.1))
      ((𝓝[>] s).curry A.v.f) (𝓝 (A.length.profile X s)) := by
  have pos : ∀ᶠ t in 𝓝[>] s, s < t := self_mem_nhdsWithin
  rw [tendsto_order]
  constructor
  · intro a ha
    rw [eventually_curry_iff]
    have right := (A.length.continuousWithinAt_profile X s).mono Set.Ioi_subset_Ici_self
    filter_upwards [pos,right.tendsto.eventually (lt_mem_nhds ha)] with t hst ha
    have ht := hs.trans hst.le
    obtain ⟨u,hu,h⟩ := A.length.exists_sec_gt ht ha
    filter_upwards [(A.tendsto_sec X t u).eventually (lt_mem_nhds h)] with j hj
    exact lt_of_lt_of_le hj ((evlen _).sec_le_profile _ (R.depth_nonneg _ ht)
      (R.depth_strictMono _ hu))
  · intro a ha
    rw [eventually_curry_iff]
    filter_upwards [pos] with t hst
    have h := (A.length.sec_le_profile X hs hst).trans_lt ha
    filter_upwards [(A.tendsto_sec X s t).eventually (gt_mem_nhds h)] with j hj
    exact lt_of_le_of_lt ((evlen _).profile_le_sec _ (R.depth_nonneg _ hs)
      (R.depth_strictMono _ hst)) hj


theorem product (X Y Z : R.cat)
    (h : ∀ᶠ i in U.f, ∀ᵐ e ∂R.law i, ∀ t, (evlen e).profile (Z.rep i) t =
      (evlen e).profile (X.rep i) t * (evlen e).profile (Y.rep i) t)
    (s : ℝ) :
    A.length.profile Z s = A.length.profile X s * A.length.profile Y s := by
  rw [← A.length.profile_clamp Z, ← A.length.profile_clamp X, ← A.length.profile_clamp Y]
  have hs := le_max_right s 0
  have : ((𝓝[>] max s 0).curry A.v.f).NeBot := by
    constructor
    intro h
    have h' : ∀ᶠ _t in 𝓝[>] max s 0, ∀ᶠ _j in A.v.f, False := by
      apply (eventually_curry_iff (p := fun _ => False)).mp
      simp [h]
    exact h'.exists.choose_spec.exists.choose_spec
  apply tendsto_nhds_unique _ ((A.tendsto_profile X hs).mul (A.tendsto_profile Y hs))
  refine (A.tendsto_profile Z hs).congr' ?_
  exact eventually_curry_iff.mpr (Eventually.of_forall fun _ => (A.ae _ h).mono fun _ hj => hj _)

end OAI.NumberTheory.Langlands.LocalRecipe.Reader
