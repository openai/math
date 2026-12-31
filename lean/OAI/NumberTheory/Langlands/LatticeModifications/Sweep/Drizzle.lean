module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Common sampled mean

Need not identify the precise integral at this stage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open Filter Topology


/-- Finite weighted subdivision shape. Combine with external
assumptions about masks, incl any necessary fit. -/
structure Rain (M G : Type*) where
  part : Type
  [fin : Fintype part]
  mask : part → M
  center : part → G
  weight : part → ℝ
  nn : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

attribute [instance] Rain.fin

variable {M G E : Type*}

namespace Rain
variable [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Rain M G)

def read (f : p.part → E) : E :=
  ∑ i, p.weight i • f i

@[simp] lemma read_const (e : E) : p.read (fun _ => e) = e := by
  rw [read,← Finset.sum_smul,p.total,one_smul]

lemma read_mem {f : p.part → E} {S : Set E}
    (h : Convex ℝ S) (hf : ∀ i, f i ∈ S) : p.read f ∈ S :=
  h.sum_mem (fun i _ => p.nn i) p.total (fun i _ => hf i)

lemma dist_read {f g : p.part → E} {δ : ℝ}
    (h : ∀ i, dist (f i) (g i) ≤ δ) : dist (p.read f) (p.read g) ≤ δ := by
  rw [read,read,dist_eq_norm_sub,← Finset.sum_sub_distrib]
  calc
    ‖_‖ ≤ _ := norm_sum_le ..
    _ ≤ ∑ i, p.weight i * δ := Finset.sum_le_sum fun i _ => by
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (p.nn i),← dist_eq_norm_sub]
      exact mul_le_mul_of_nonneg_left (h i) (p.nn i)
    _ = _ := by rw [← Finset.sum_mul,p.total,one_mul]


lemma lim_read {I : Type*} {L : Filter I} {F : I → p.part → E} {f}
    (h : ∀ i, Tendsto (fun x => F x i) L (𝓝 (f i))) :
    Tendsto (fun x => p.read (F x)) L (𝓝 (p.read f)) :=
  tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.smul (h i))

end Rain

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Drizzle (M G : Type*) := ℕ → Rain M G

namespace Drizzle

variable (r : Drizzle M G)

/-- One barycenter formula per fixed sampling sequence. For instance
sample the tag-orbit of a weight in a chamber. -/
def av (f : G → E) : E :=
  limUnder (Ultrafilter.of (atTop : Filter ℕ)) (fun n => (r n).read (f ∘ (r n).center))

def In (K : Set G) : Prop :=
  ∀ n i, (r n).center i ∈ K

lemma average [CompleteSpace E] {f : G → E} {K}
    (rt : r.In K) (hf : TotallyBounded (f '' K)) :
    av r f ∈ closedConvexHull ℝ (f '' K) ∧
    Tendsto (fun n => (r n).read (f ∘ (r n).center)) (Ultrafilter.of (atTop : Filter ℕ))
      (𝓝 (av r f)) := by
  rw [closedConvexHull_eq_closure_convexHull]
  let k := hf.convexHull.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨a,ha,t⟩ := k.ultrafilter_le_nhds'
    ((Ultrafilter.of (atTop : Filter ℕ)).map (fun n => (r n).read (f ∘ (r n).center))) (by
      rw [Ultrafilter.mem_map]
      refine Filter.Eventually.of_forall fun n => subset_closure ?_
      exact (r n).read_mem (convex_convexHull ..) fun i => subset_convexHull ℝ _ ⟨_, rt _ _, rfl⟩)

  have e : av r f = a := Filter.Tendsto.limUnder_eq t
  rw [e]
  exact ⟨ha,t⟩

end Drizzle
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
