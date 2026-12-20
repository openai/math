module

public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Weighted product rank lattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {ι : Type*}

/-- Product with specified positive weights (need not sum to 1).
Type synonym; metric d1, not the sup metric. -/
def WProd (L : ι → Type*) (_w : ι → {r : ℝ // 0 < r}) : Type _ := ∀ i, L i

namespace WProd

variable {L : ι → Type*} {w : ι → {r : ℝ // 0 < r}}

def mk (f : ∀ i, L i) : WProd L w := f

@[simp] lemma mk_apply (f : ∀ i, L i) (i : ι) : (mk f : WProd L w) i = f i := rfl

@[ext] lemma ext {x y : WProd L w} (h : ∀ i, x i = y i) : x = y :=
  congrArg mk (funext h)

variable [∀ i, RankLat (L i)]

instance : CompleteLattice (WProd L w) :=
  inferInstanceAs (CompleteLattice (∀ i, L i))

lemma le_iff (x y : WProd L w) : x ≤ y ↔ ∀ i, x i ≤ y i := Iff.rfl

@[simp] lemma bot_apply (i : ι) : (⊥ : WProd L w) i = ⊥ := rfl
@[simp] lemma top_apply (i : ι) : (⊤ : WProd L w) i = ⊤ := rfl

@[simp] lemma inf_apply (x y : WProd L w) (i : ι) : (x ⊓ y) i = x i ⊓ y i := rfl
@[simp] lemma sup_apply (x y : WProd L w) (i : ι) : (x ⊔ y) i = x i ⊔ y i := rfl

variable [Fintype ι]

instance : ValLat (WProd L w) where
  len x := ∑ i, (w i).1 * len (x i)
  len_mono _ _ h := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (len_mono (h i)) (w i).2.le
  len_val x y := by
    simp only [inf_apply, sup_apply, ← Finset.sum_add_distrib, ← mul_add, len_val]

lemma len_eq (x : WProd L w) : len x = ∑ i, (w i).1 * len (x i) := rfl

lemma gap_eq (x y : WProd L w) :
    gap x y = ∑ i, (w i).1 * gap (x i) (y i) := by
  simp [gap, len_eq, mul_sub, Finset.sum_sub_distrib]

instance : Strict (WProd L w) where
  strictMono_len := by
    intro x y h
    rw [len_eq, len_eq]
    have : ∃ i, ¬ y i ≤ x i := not_forall.mp h.not_ge
    obtain ⟨i,hi⟩ := this
    exact Finset.sum_lt_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (len_mono (h.le j)) (w j).2.le)
      ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left
        (strictMono_len (lt_of_le_not_ge (h.le i) hi)) (w i).2⟩

instance : MetricSpace (WProd L w) := rankMetric _

lemma dist_eq (x y : WProd L w) :
    dist x y = ∑ i, (w i).1 * dist (x i) (y i) := by
  change d1 x y = _
  simp only [dist_eq_d1, d1, gap_eq, mul_add, Finset.sum_add_distrib]

lemma uniformContinuous_apply (i : ι) :
    UniformContinuous (fun x : WProd L w => x i) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨_, mul_pos (w i).2 hε, ?_⟩
  intro x y h
  rw [dist_eq] at h
  exact (mul_lt_mul_iff_right₀ (w i).2).mp ((Finset.single_le_sum (fun j _ =>
    mul_nonneg (w j).2.le (dist_nonneg (x := x j) (y := y j))) (Finset.mem_univ i)).trans_lt h)

lemma tendsto_iff {α : Type*} {f : α → WProd L w} {p : Filter α} {x : WProd L w} :
    Tendsto f p (𝓝 x) ↔ ∀ i, Tendsto (fun a => f a i) p (𝓝 (x i)) := by
  refine ⟨fun h i => ((uniformContinuous_apply i).continuous.tendsto _).comp h, fun h => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq]
  simpa using tendsto_finsetSum Finset.univ (fun i _ =>
    (tendsto_iff_dist_tendsto_zero.mp (h i)).const_mul (w i).1)

instance : RankLat (WProd L w) where
  len_bot := by simp [len_eq]
  dist_eq_d1 _ _ := rfl
  strict := inferInstance
  complete := by
    constructor
    intro p hp
    have := hp.1
    choose x h using fun i => cauchy_iff_exists_le_nhds.mp
      (hp.map (uniformContinuous_apply i))
    exact ⟨mk x, tendsto_id'.mp (tendsto_iff.mpr h)⟩

lemma total_eq : total (WProd L w) = ∑ i, (w i).1 * total (L i) := rfl

end WProd
end OAI.NumberTheory.ShaFiniteness
