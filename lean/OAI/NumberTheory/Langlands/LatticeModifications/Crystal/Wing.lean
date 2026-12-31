module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Gate
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

/-!
# Positive closure of a cone
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal


open Filter Set
open scoped Topology

variable {ι : Type*}
  {K : Set (ι → ℝ)} {z z' : ι → ℝ}

def wing (K : Set (ι → ℝ)) :=
  closure K ∩ {z | ∀ i, 0 < z i}

namespace GoodCone

variable (k : GoodCone K)
include k

lemma toWing (hz : z ∈ K) : z ∈ wing K :=
  ⟨subset_closure hz, k.pos hz⟩

lemma wing_smul {a : ℝ} (ha : 0 < a) (hz : z ∈ wing K) :
    a • z ∈ wing K :=
  ⟨(MapsTo.closure (f := (a • ·)) (t := K) (s := K)
    (fun _ => k.smul_mem ha) (by fun_prop)) hz.1, fun _ => mul_pos ha (hz.2 _)⟩

lemma convex_wing : Convex ℝ (wing K) :=
  k.convex.closure.inter fun _ hz _ hz' _ _ ha hb he i =>
    convex_Ioi (0:ℝ) (hz i) (hz' i) ha hb he

/-- Inner point between two rays. -/
lemma between [Fintype ι] (hz : z ∈ wing K) {a b : ℝ} (hb : 0 < b) (hab : a < b) :
    ∃ y ∈ K, a • z ≤ y ∧ y ≤ b • z := by
  obtain ⟨t, ht, htb⟩ := exists_between (max_lt hb hab)
  obtain ⟨ht, hta⟩ := max_lt_iff.mp ht
  let l := 𝓝[K] (t • z)
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (k.wing_smul ht hz).1

  refine Eventually.exists (f := l) ?_
  refine Eventually.and self_mem_nhdsWithin ((eventually_all.mpr ?_).and (eventually_all.mpr ?_))
  · intro i
    exact ((continuous_apply i).continuousAt.mono_left nhdsWithin_le_nhds).eventually
      (le_mem_nhds (mul_lt_mul_of_pos_right hta (hz.2 i)))
  · intro i
    exact ((continuous_apply i).continuousAt.mono_left nhdsWithin_le_nhds).eventually
      (ge_mem_nhds (mul_lt_mul_of_pos_right htb (hz.2 i)))

end GoodCone

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal
