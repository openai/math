module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SurfaceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.JoinAPI
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Chart of section degrees

We extend degrees in integral probe directions quadratically to produce the
B-block input (`Entangle.BlockB`) for joining.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

variable {L V : Type} [CompleteLattice L] [Ranked L]
section
variable (M : MirrorData L V)

theorem regular_pair {U W : L} (hu : M.regular U) (hw : M.regular W) :
    M.regular (U ⊔ W) ∧ M.regular (U ⊓ W) := by
  rw [regular, regular, ← forall_and]
  intro x
  rw [← EReal.add_ne_bot_iff]
  exact ne_of_gt ((bot_lt_iff_ne_bot.mpr (EReal.add_ne_bot_iff.mpr ⟨hu x,hw x⟩)).trans_le
    ((M.d x).supermod U W))

theorem val_super {U W : L} (hu : M.regular U) (hw : M.regular W) (x : V) :
    M.val x U + M.val x W ≤ M.val x (U ⊔ W) + M.val x (U ⊓ W) := by
  obtain ⟨hs,hi⟩ := M.regular_pair hu hw
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add, M.val_eq (hu _),
    M.val_eq (hw _), M.val_eq (hs _), M.val_eq (hi _)]
  exact (M.d x).supermod U W

variable {ι : Type}

open scoped Classical in
/-- Integral probe at basis vector. -/
def unit (i : ι) : ι → ℤ := fun j => if i = j then 1 else 0

variable [Fintype ι]

theorem unit_sum (x : ι → ℤ) : ∑ i, x i • unit i = x := by
  classical
  funext j
  simp [unit, Finset.sum_apply]

theorem closure_units :
    AddSubgroup.closure (Set.range unit) = (⊤ : AddSubgroup (ι → ℤ)) := by
  refine top_unique fun x _ => ?_
  rw [← unit_sum x]
  exact AddSubgroup.sum_mem _ fun i _ =>
    AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _

theorem unit_expand (f : (ι → ℤ) →+ ℝ) (x : ι → ℤ) :
    f x = ∑ i, x i * f (unit i) := by
  conv_lhs => rw [← unit_sum x]
  simp only [map_sum, map_zsmul]
  simp

namespace QuadLaw
variable {M : MirrorData L (ι → ℤ)} (h : M.QuadLaw)
include h

theorem regular_iff_units (u : L) :
    M.regular u ↔ M.d 0 u ≠ ⊥ ∧ ∀ i, M.d (unit i) u ≠ ⊥ := by
  refine ⟨fun hu => ⟨hu _, fun _ => hu _⟩, fun ⟨h0,hu⟩ =>
    h.regular_of_span closure_units h0 ?_⟩
  rintro _ ⟨i,rfl⟩
  exact hu i

variable {u : L} (hu : M.regular u)
include hu

theorem cross_left_expand (x y : ι → ℤ) :
    M.cross x y u = ∑ i, x i * M.cross (unit i) y u :=
  unit_expand ⟨⟨fun z => M.cross z y u, h.cross_zero_left hu _⟩,
    fun _ _ => h.cross_add_left hu _ _ _⟩ x

theorem cross_expand (x y : ι → ℤ) :
    M.cross x y u = ∑ i, ∑ j, x i * (y j : ℝ) * M.cross (unit i) (unit j) u := by
  rw [h.cross_left_expand hu]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [M.cross_comm, h.cross_left_expand hu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [M.cross_comm, mul_assoc]

theorem val_expand (x : ι → ℤ) :
    M.val x u = ∑ i, ∑ j, x i * (x j : ℝ) * M.cross (unit i) (unit j) u := by
  rw [← h.cross_self hu, h.cross_expand hu]

end QuadLaw
end

open Entangle Filter Topology
open scoped NNReal Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι]

private theorem round_lim (x : ℝ) :
    Tendsto (fun n : ℝ => n⁻¹ * ⌊x*n⌋) atTop (𝓝 x) := by
  have lo : Tendsto (fun n : ℝ => x - 1/n) atTop (𝓝 x) := by
    simpa only [sub_zero, id_eq] using
      (tendsto_const_nhds (x := x)).sub (tendsto_const_nhds.div_atTop tendsto_id)
  simp_rw [← div_eq_inv_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ hn).mpr (Int.floor_le _)

/-- Comparison on integral probes implies comparison on the second
block of all tests. -/
theorem le_test (f g : Test ι →ₗ[ℝ] ℝ)
    (h : ∀ x : ι → ℤ, f (probeB x) ≤ g (probeB x))
    {X : Test ι} (hX : X ∈ tests ι) :
    f (focus 1 (sym X)) ≤ g (focus 1 (sym X)) := by
  refine tests_induction (p := fun Y => f (focus 1 Y) ≤ g (focus 1 Y)) hX ?_ ?_
  · intro A B ha hb
    simpa only [map_add] using add_le_add ha hb
  intro b y
  by_cases hb : 1 = b
  swap
  · simp [focus_probe_of_ne hb]
  subst b
  rw [focus_probe]
  let x := fun n : ℝ => fun i => ⌊y i * n⌋
  have lim : Tendsto (fun n : ℝ => n⁻¹ • (fun i => (x n i : ℝ))) atTop (𝓝 y) :=
    tendsto_pi_nhds.mpr fun i => round_lim (y i)
  have cont : Continuous (probe (ι := ι) 1) := by
    refine continuous_pi fun b => ?_
    by_cases hb : b = 1 <;> simp [probe, hb]
    all_goals fun_prop
  replace lim := (cont.tendsto y).comp lim
  refine le_of_tendsto_of_tendsto'
    ((f.continuous_of_finiteDimensional.tendsto _).comp lim)
    ((g.continuous_of_finiteDimensional.tendsto _).comp lim) fun n => ?_
  simp only [Function.comp_apply, probe_smul, map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h (x n)) (sq_nonneg _)

variable (M : MirrorData L (ι → ℤ))

def Growth : Prop :=
  ∃ C : ℝ, ∀ u, M.regular u → ∀ x, M.val x u ≤ C * ∑ i, (x i : ℝ)^2

/-- Quadratic extension on the second block. -/
def linear (u : L) : Test ι →ₗ[ℝ] ℝ where
  toFun X := ∑ i, ∑ j, sym X 1 i j * M.cross (unit i) (unit j) u
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum, mul_assoc]

theorem linear_apply (u : L) (X : Test ι) :
    M.linear u X = ∑ i, ∑ j, sym X 1 i j * M.cross (unit i) (unit j) u := rfl

theorem linear_focus (u : L) (X : Test ι) :
    M.linear u (focus 1 X) = M.linear u X := by
  simp [linear_apply, ← focus_sym, focus_apply]

theorem linear_sym (u : L) (X : Test ι) :
    M.linear u (sym X) = M.linear u X := by simp [linear_apply]

theorem linear_bot : M.linear ⊥ = 0 :=
  LinearMap.ext fun X => by simp [linear_apply, cross, val]

section
variable (q : M.QuadLaw)
include q

theorem linear_probe {u : L} (hu : M.regular u) (x : ι → ℤ) :
    M.linear u (probeB x) = M.val x u := by
  rw [q.val_expand hu]
  simp [linear_apply, probeB, probe_apply, Matrix.vecMulVec_apply]

theorem linear_mixed {u : L} (hu : M.regular u) (x y : ι → ℤ)
    {κ : Fin 2 → ℝ} (hk : κ 1 = 1) :
    M.linear u (mixedB κ x y) = M.cross x y u := by
  have hm : mixedB κ x y = (2:ℝ)⁻¹ • (probeB (x+y) - probeB x - probeB y) := by
    simp [mixedB, hk, mix_polar, probeB, Pi.add_def]
  rw [hm, map_smul, map_sub, map_sub, M.linear_probe q hu,
    M.linear_probe q hu, M.linear_probe q hu, smul_eq_mul, cross]
  ring

theorem linear_super {X : Test ι} (hx : X ∈ tests ι)
    {u v : L} (hu : M.regular u) (hv : M.regular v) :
    M.linear u X + M.linear v X ≤ M.linear (u ⊔ v) X + M.linear (u ⊓ v) X := by
  have ht := le_test (M.linear u + M.linear v)
    (M.linear (u ⊔ v) + M.linear (u ⊓ v)) ?_ hx
  · simpa [linear_focus, linear_sym] using ht
  · obtain ⟨hs,hi⟩ := M.regular_pair hu hv
    intro x
    simpa [M.linear_probe q hu, M.linear_probe q hv,
      M.linear_probe q hs, M.linear_probe q hi] using M.val_super hu hv x

theorem linear_bound {C : ℝ} {X : Test ι} (hx : X ∈ tests ι)
    {u : L} (hu : M.regular u) (hc : ∀ x, M.val x u ≤ C * ∑ i, (x i : ℝ)^2) :
    M.linear u X ≤ C * ∑ i, sym X 1 i i := by
  let g : Test ι →ₗ[ℝ] ℝ :=
    { toFun := fun Y => C * ∑ i, Y 1 i i
      map_add' := by intros; simp [Finset.sum_add_distrib, mul_add]
      map_smul' := by intros; simp [← Finset.mul_sum]; ring }
  have ht := le_test (M.linear u) g ?_ hx
  · simpa [linear_focus, linear_sym, g, focus_apply] using ht
  · intro x
    rw [M.linear_probe q hu]
    simpa [g, probeB, probe_apply, Matrix.vecMulVec_apply, sq] using hc x

def chart (q : M.QuadLaw) (g : M.Growth) : Chart L ι where
  reg := M.regular
  deg := M.linear
  reg_bot := M.regular_bot
  reg_top := M.regular_top
  reg_sup hu hv := (M.regular_pair hu hv).1
  reg_inf hu hv := (M.regular_pair hu hv).2
  deg_bot := M.linear_bot
  deg_sym _ := M.linear_sym _
  supermod _ hx := M.linear_super q hx
  bounded X hx := by
    obtain ⟨C,hc⟩ := g
    exact ⟨_, fun u hu => M.linear_bound q hx hu (hc u hu)⟩

theorem chart_only (g : M.Growth) : (M.chart q g).Only 1 :=
  fun _ _ => M.linear_focus _

theorem deck :
    ∃ n, ∃ d : Fin n → ι → ℤ, ∀ u, (∀ i, M.d (d i) u ≠ ⊥) → M.regular u := by
  classical
  let f : Option ι → ι → ℤ := fun i => i.elim 0 unit
  let e := Fintype.equivFin (Option ι)
  refine ⟨_, fun i => f (e.symm i), fun u hu => ?_⟩
  have hf (i) : M.d (f i) u ≠ ⊥ := by simpa using hu (e i)
  exact (q.regular_iff_units u).mpr ⟨hf none, fun i => hf (some i)⟩

omit q
open Chart

private theorem double {K : Type} [Fintype K] (u : K → L) (s t h : K → ℝ) :
    (∑ i, ∑ j, (s i*t j + s j*t i - 2*h i*h j)*rk (u i ⊓ u j)) =
      (∑ i, s i * bill u t (u i)) + (∑ i, t i * bill u s (u i)) -
        2 * ∑ i, h i * bill u h (u i) := by
  simp only [bill, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

include q
theorem tiltedEuler_chart (g : M.Growth)
    (x y : ι → ℤ) {κ : Fin 2 → ℝ} (hk : κ 1 = 1)
    {K : Type} [Fintype K] (u : K → L) (s t : K → ℝ≥0) (h : K → ℝ)
    (hu : ∀ i, M.regular (u i)) :
    M.tiltedEuler x y s t h u = M.e x y +
      sideCost u ((M.chart q g).d (probeB x)) (fun i => s i)
        ((M.chart q g).d (probeB y)) (fun i => t i) -
      tailCost u ((M.chart q g).d (mixedB κ x y)) h := by
  rw [tiltedEuler, double u (fun i => s i) (fun i => t i),
    bill_sym u (fun i => t i) (fun i => s i)]
  simp only [sideCost, tailCost, Chart.d, chart, M.linear_probe q (hu _),
    M.linear_mixed q (hu _) _ _ hk, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring
end

theorem blockB [CutOK L] (base : M.Basic) (q : M.QuadLaw) (g : M.Growth)
    (c : M.CompatLaw) (κ : Fin 2 → ℝ) (e : Form (Test ι))
    (hk : κ 1 = 1) (he : ∀ x y, e (probeB x) (probeB y) ≤ M.e x y) :
    BlockB (M.chart q g) M.d κ e where
  only := M.chart_only q g
  finite x := (base.bounded x).l2
  on x v hv := by
    change M.regular v at hv
    rw [← M.val_eq (hv x), ← M.linear_probe q hv]
    rfl
  deck := M.deck q
  compat x y _ _ u s t h hu hh F := by
    refine le_trans (add_le_add_right (EReal.coe_le_coe_iff.mpr ?_) _) (c x y s t h u hu hh F)
    rw [M.tiltedEuler_chart q g x y hk _ _ _ _ hu]
    gcongr
    exact he x y

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData
