module

public import OAI.NumberTheory.Langlands.UltraRealization.RecoveryTheory
public import OAI.NumberTheory.Langlands.Surplus
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Recovery of relaxed degrees

`Tame.recovers`: single objective. `TamePair.recovers`: both pure and
mixed objectives (uniform scaled error bound). Thus most conclusions
of Paper 9 `sr:th:23:limit` via RecoveryTheory. We allow different domains
and assume closedness of input pure axes; see also `Concave.Close`.

We also give recovery criteria for partial realizations whose image is
stable under the stage proximal maps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UltraRealization

open Filter
open scoped Topology

variable {ι : Type*} {U : UFrame ι} {X : Type*} {Y : ι → Type*}
  [PseudoMetricSpace X] [∀ i, PseudoMetricSpace (Y i)]
variable {R : UltraRealization U X Y} {x y : X} {u v : ∀ i, Y i}

variable {g : ∀ i, Concave (Y i)} {c : ι → ℝ} {t r : ℝ}

variable {o : X}

/-- Stability under proximal maps. -/
def Stable (R : UltraRealization U X Y) (g : ∀ i, Concave (Y i)) : Prop :=
  ∀ x, ∀ ⦃t : ℝ⦄, 0 < t → ∃ y, R.Realizes (fun i => (g i).prox t (R.rep x i)) y

-- First a bound on scaled prox distance to the control point and
-- absolute value of the re-centered objective there.
private lemma bounds (A B C M t : ℝ) (ht : 0 < t) :
    ∃ K : ℝ, ∀ d v : ℝ, v ≤ A * d + B → C + d ^ 2 / (2 * t) ≤ v + M →
      0 ≤ d → d ≤ K ∧ |v| ≤ K := by
  let D := 1 + 4 * t * (B + M - C + t * A ^ 2)
  refine ⟨max D (max (|A| * D + B) (M - C)), ?_⟩

  intro d v hv hv' hd
  have h1 := (div_le_iff₀ (by positivity)).mp (show d ^ 2 / (2 * t) ≤ A * d + B + M - C by linarith)
  have dle : d ≤ D := by
    unfold D
    nlinarith [sq_nonneg (d - 2 * t * A), sq_nonneg (d - 1 / 2)]
  refine ⟨le_max_of_le_left dle, le_max_of_le_right (abs_le'.mpr ⟨?_, ?_⟩)⟩
  · exact le_max_of_le_left (hv.trans (by gcongr; exact le_abs_self _))
  · exact le_max_of_le_right (by linarith [show 0 ≤ d ^ 2 / (2 * t) by positivity])

variable [∀ i, CAT0 (Y i)] [∀ i, CompleteSpace (Y i)]

lemma Tame.prox_bounds (h : R.Tame o g c) (hu : R.Realizes u x) (ht : 0 < t) :
    ∃ K, ∀ᶠ i in U.f,
      R.scale i * dist ((g i).prox t (u i)) (R.rep o i) ≤ K ∧
      |R.value g c i ((g i).prox t (u i))| ≤ K := by
  obtain ⟨w, hw, A, B, C, hc⟩ := h
  obtain ⟨M, hM⟩ := exists_gt (dist x o ^ 2 / (2 * t))
  obtain ⟨K, hK⟩ := bounds A B C M t ht
  refine ⟨K + 1, ?_⟩
  have hu' := ((hu.tendsto_dist hw).pow 2).div_const (2 * t)
  filter_upwards [hc, hu'.eventually (ge_mem_nhds hM),
    Tendsto.eventually hw (ge_mem_nhds zero_lt_one)] with i hi mi wi
  let z := (g i).prox t (u i)
  have low := env_gap (R := R) (c := c) ht (u i) hi.1
  rw [env_eq ht] at low
  have hh : C + (R.scale i * dist z (w i)) ^ 2 / (2 * t) ≤ R.value g c i z + M := by
    linarith [hi.2.1, show 0 ≤ (R.scale i * dist (u i) z) ^ 2 / (2 * t) by positivity]
  obtain ⟨hk, hk'⟩ := hK _ _ (hi.2.2 z ((g i).prox_mem ht _)) hh
    (mul_nonneg (R.pos i).le dist_nonneg)
  refine ⟨?_, hk'.trans (le_add_of_nonneg_right zero_le_one)⟩
  exact (mul_le_mul_of_nonneg_left (dist_triangle z ..) (R.pos i).le).trans
    (by rw [mul_add]; exact add_le_add hk wi)

lemma Tame.stable (h : R.Tame o g c) (hF : R.Full) : R.Stable g := by
  intro x t ht
  obtain ⟨K, hK⟩ := h.prox_bounds (R.realizes_rep x) ht
  exact hF _ o K (hK.mono fun _ hi => hi.1)

variable [CAT0 X]

omit [∀ i, CompleteSpace (Y i)] in
lemma Tame.upper (h : R.Tame o g c) (hu : R.Realizes u x)
    {a : ι → ℝ} (ha : Tendsto a U.f (𝓝 r))
    (hv : ∀ᶠ i in U.f, u i ∈ (g i).dom ∧ a i ≤ R.value g c i (u i)) :
    x ∈ (R.ultra o g c).dom ∧ r ≤ R.ultra o g c x := by
  refine h.canClose.spec.mp (Concave.mem_relax.mpr (fun ε hε => ?_))
  obtain ⟨b, hb, hb'⟩ := exists_between (sub_lt_self r hε)
  refine ⟨x, b, ⟨u, hu, ?_⟩, by simpa, hb⟩
  filter_upwards [ha.eventually (le_mem_nhds hb'), hv] with i hi vi
  exact ⟨vi.1, hi.trans vi.2⟩

omit [∀ i, CompleteSpace (Y i)] in
lemma Tame.M_le (h : R.Tame o g c) (hu : R.Realizes u x) (ht : 0 < t)
    (hr : Tendsto (fun i => R.env g c t i (u i)) U.f (𝓝 r)) :
    (R.ultra o g c).M t x ≤ r := by
  refine Concave.M_le _ (fun y hy => ?_)
  rw [sub_le_iff_le_add]
  refine Concave.le_of_relax (f := fun y => r + dist x y ^ 2 / (2 * t))
    (by fun_prop) ?_ (h.canClose.spec.mpr ⟨hy, le_rfl⟩)

  rintro z b ⟨w, hw, he⟩
  refine ge_of_tendsto (hr.add (((hu.tendsto_dist hw).pow 2).div_const (2 * t)))
    (he.mono fun i hi => hi.2.trans (sub_le_iff_le_add.mp (le_env ht _ hi.1)))

variable [CompleteSpace X]

lemma Tame.recovery_at (h : R.Tame o g c) (hu : R.Realizes u x) (ht : 0 < t)
    (hy : R.Realizes (fun i => (g i).prox t (u i)) y) :
    Tendsto (fun i => R.env g c t i (u i)) U.f (𝓝 ((R.ultra o g c).M t x)) ∧
    R.Realizes (fun i => (g i).prox t (u i)) ((R.ultra o g c).prox t x) := by
  obtain ⟨K, hK⟩ := h.prox_bounds hu ht
  obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := -K) (b := K)).ultrafilter_le_nhds
    (U.ultra.map fun i => R.value g c i ((g i).prox t (u i)))
    (le_principal_iff.mpr (hK.mono fun i hi => abs_le.mp hi.2))
  change Tendsto _ U.f _ at ha
  obtain ⟨hm, hv⟩ := h.upper hy ha (.of_forall fun i => ⟨(g i).prox_mem ht _, le_rfl⟩)
  have he : Tendsto (fun i => R.env g c t i (u i)) U.f (𝓝 (a - dist x y ^ 2 / (2 * t))) := by
    simp only [env_eq ht]
    exact ha.sub (((hu.tendsto_dist hy).pow 2).div_const _)
  have ge := h.M_le hu ht he

  constructor
  · rw [le_antisymm ge ((sub_le_sub_right hv _).trans ((R.ultra o g c).le_M ht x hm))]
    exact he
  have hz := (R.ultra o g c).dist_prox_eq_zero ht x hm (ge.trans (by gcongr))
  have tend := hy.tendsto_dist (R.realizes_rep ((R.ultra o g c).prox t x))
  rwa [dist_comm y, hz] at tend

lemma Tame.recovers_of_stable (h : R.Tame o g c) (hs : R.Stable g) :
    R.Recovers (R.ultra o g c) g c where
  M x _ ht := (h.recovery_at (R.realizes_rep x) ht (hs x ht).choose_spec).1
  prox x _ ht := (h.recovery_at (R.realizes_rep x) ht (hs x ht).choose_spec).2

lemma Tame.recovers (h : R.Tame o g c) (hF : R.Full) :
    R.Recovers (R.ultra o g c) g c :=
  h.recovers_of_stable (h.stable hF)

end OAI.NumberTheory.Langlands.UltraRealization

namespace OAI.NumberTheory.Langlands.UltraRealization

open Filter
open scoped Topology

variable {ι : Type*} {U : UFrame ι} {X : Type*} {Y : ι → Type*}
  [PseudoMetricSpace X] [∀ i, PseudoMetricSpace (Y i)]
variable {R : UltraRealization U X Y} {x y : X} {u v : ∀ i, Y i}

variable {D : DegreePair X} {E : ∀ i, DegreePair (Y i)} {ch cv : ι → ℝ} {a b : ℝ}

/-- Stage error is eventually bounded in realization units. -/
def ErrorBound (R : UltraRealization U X Y) (E : ∀ i, DegreePair (Y i)) : Prop :=
  ∃ C, ∀ᶠ i in U.f, ∃ A, (E i).HasError A ∧ R.scale i ^ 2 * A ≤ C

variable [CAT0 X] [CompleteSpace X] [∀ i, CAT0 (Y i)]

lemma Recovers.same_mix {f : Concave X} (ha : 0 < a) (hb : 0 < b)
    (hm : R.Recovers f (fun i => (E i).mix a b) (fun i => a * ch i + b * cv i))
    (hh : R.Recovers D.h (fun i => (E i).h) ch)
    (hv : R.Recovers D.v (fun i => (E i).v) cv)
    (he : R.ErrorBound E) :
    f.Same (D.mix a b) := by
  obtain ⟨C, hC⟩ := he
  refine DegreePair.sandwich ha hb (C * (a + b) ^ 2) ?_ ?_
  · intro s t hs ht x
    refine le_of_tendsto_of_tendsto (hm.M x (by positivity))
      (((hh.M x hs).const_mul a).add ((hv.M x ht).const_mul b)) (.of_forall fun i => ?_)
    dsimp only
    linear_combination (R.scale i) ^ 2 * (E i).upper ha hb hs ht (R.rep x i)

  · intro t ht x
    refine le_of_tendsto_of_tendsto
      ((((hh.M x (mul_pos ht ha)).const_mul a).add
        ((hv.M x (mul_pos ht hb)).const_mul b)).sub_const _) (hm.M x ht) ?_
    filter_upwards [hC] with i hi
    obtain ⟨A, hA, le⟩ := hi
    linear_combination (R.scale i) ^ 2 * hA.lower ha hb ht (R.rep x i) + t * (a + b) ^ 2 * le

variable [∀ i, CompleteSpace (Y i)] {o : X}

lemma TamePair.recovers_of_stable (h : R.TamePair o E ch cv)
    (he : R.ErrorBound E)
    (sh : R.Stable fun i => (E i).h) (sv : R.Stable fun i => (E i).v)
    (sm : ∀ a b : ℝ, 0 < a → 0 < b → R.Stable fun i => (E i).mix a b) :
    R.RecoversPair (R.ultraPair o E ch cv) E ch cv := by
  have hh := h.h.recovers_of_stable sh
  have hv := h.v.recovers_of_stable sv
  refine ⟨hh, hv, fun {a b} ha hb => ?_⟩
  have hm := (h.mix ha hb).recovers_of_stable (sm a b ha hb)
  exact hm.same (hm.same_mix ha hb hh hv he)

lemma TamePair.recovers (h : R.TamePair o E ch cv) (he : R.ErrorBound E) (hF : R.Full) :
    R.RecoversPair (R.ultraPair o E ch cv) E ch cv :=
  h.recovers_of_stable he (h.h.stable hF) (h.v.stable hF) fun _ _ ha hb =>
    (h.mix ha hb).stable hF

end OAI.NumberTheory.Langlands.UltraRealization
