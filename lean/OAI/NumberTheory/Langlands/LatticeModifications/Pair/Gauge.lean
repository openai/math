module

public import OAI.NumberTheory.Langlands.UFrame.Snap
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-!
# Linear mass units

We will allow *unbounded* masses in localization. So our limiting
quantities in given units are taken as hyperreals modulo infinitesimals.
The map `bar` takes values in the hyperreals, normalizing by
`UFrame.snap`. In particular it preserves all real linear inequalities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

variable {I : Type}

/-- Unit weights and ultrafilter for localization. -/
structure Gauge (I : Type) where
  u : UFrame I
  weight : I → ℝ
  pos (i) : 0 < weight i

namespace Gauge

open Analysis.Langlands

open Filter Topology

def one (u : UFrame I) : Gauge I := ⟨u, fun _ => 1, fun _ => one_pos⟩

variable (g : Gauge I)

abbrev f := g.u.f
abbrev K := g.u.H ℝ

def bar (a : I → ℝ) : g.K :=
  g.u.snap (g.u.cls fun i => g.weight i * a i)

theorem bar_nonneg {a : I → ℝ} (h : ∀ᶠ i in g.f, 0 ≤ a i) :
    0 ≤ g.bar a := by
  apply g.u.snap_nonneg
  ultra [h] with i hi
  exact mul_nonneg (g.pos i).le hi

theorem mono {a b : I → ℝ} (h : ∀ᶠ i in g.f, a i ≤ b i) :
    g.bar a ≤ g.bar b := by
  apply g.u.snap_mono
  ultra [h] with i hi
  exact mul_le_mul_of_nonneg_left hi (g.pos i).le

theorem congr {a b : I → ℝ} (h : ∀ᶠ i in g.f, a i = b i) :
    g.bar a = g.bar b :=
  le_antisymm (g.mono (h.mono fun _ => Eq.le)) (g.mono (h.mono fun _ => Eq.ge))

theorem nonneg {a : I → ℝ} (h : ∀ i, 0 ≤ a i) : 0 ≤ g.bar a :=
  g.bar_nonneg (.of_forall h)

theorem le {a b : I → ℝ} (h : ∀ i, a i ≤ b i) : g.bar a ≤ g.bar b :=
  g.mono (.of_forall h)

@[simp] theorem bar_zero : g.bar (fun _ => 0) = 0 := by
  unfold bar
  rw [← map_zero g.u.snap]
  apply congrArg
  ultra with i; exact mul_zero _

variable (a b : I → ℝ)

theorem bar_add : g.bar (fun i => a i + b i) = g.bar a + g.bar b := by
  rw [bar, bar, bar, ← map_add]; apply congrArg
  ultra with i; exact mul_add ..

theorem bar_neg : g.bar (fun i => - a i) = -g.bar a := by
  rw [bar, bar, ← map_neg]; apply congrArg
  ultra with i; exact mul_neg ..

theorem bar_sub : g.bar (fun i => a i - b i) = g.bar a - g.bar b := by
  simp only [sub_eq_add_neg, bar_add, bar_neg]

theorem bar_mul (c : ℝ) :
    g.bar (fun i => c * a i) = g.u.std c * g.bar a := by
  rw [bar, bar, mul_comm, ← g.u.snap_mul_std]
  apply congrArg; ultra with i
  rw [mul_comm c, ← mul_assoc]

theorem bar_abs : g.bar (fun i => |a i|) = |g.bar a| := by
  rw [bar, bar, ← g.u.snap_abs]
  apply congrArg; ultra with i
  rw [abs_mul, abs_of_pos (g.pos i)]

theorem bar_sum {J : Type*} (s : Finset J) (z : I → J → ℝ) :
    g.bar (fun i => ∑ j ∈ s, z i j) = ∑ j ∈ s, g.bar (fun i => z i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp only [Finset.sum_insert h, bar_add, ih]


theorem bar_tendsto (r : ℝ) :
    g.bar a = g.u.std r ↔ Tendsto (fun i => g.weight i * a i) g.f (𝓝 r) := by
  rw [bar, ← g.u.snap_std r, g.u.snap_eq_snap, infinitesimal_iff]
  constructor
  · intro h
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    obtain ⟨n,hn⟩ := exists_nat_gt (1 / ε)
    have hn' : (0:ℝ) < n := lt_trans (by positivity) hn
    specialize h n
    ultra [h] with i hi
    rw [Real.dist_eq]
    exact lt_of_mul_lt_mul_left (hi.trans ((div_lt_iff₀ hε).mp hn)) hn'.le
  · intro h n
    have hs : Tendsto (fun i => (n:ℝ) * |g.weight i * a i - r|) g.f (𝓝 0) := by
      simpa using (h.sub_const r).abs.const_mul (n:ℝ)
    have ht := hs.eventually (gt_mem_nhds zero_lt_one)
    ultra [ht] with i hi
    exact hi

theorem bar_eq_zero :
    g.bar a = 0 ↔ Tendsto (fun i => g.weight i * a i) g.f (𝓝 0) :=
  g.bar_tendsto a 0

end Gauge
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
