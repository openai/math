module

public import OAI.NumberTheory.Langlands.GridAPI
public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Concave.MoreauSlope
import OAI.NumberTheory.Langlands.ScoreComplete

/-!
# Regularity and approximation via samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Set _root_.Filter Topology

theorem Concave.tendsto_of_slope_band {X : Type*} [PseudoMetricSpace X]
    {f : Concave X} {ι : Type*} {l : Filter ι} {u : ι → X} {x} {b}
    (hx : f.SlopeLe x b) (hu : Tendsto u l (𝓝 x)) (hb : ∀ i, f.SlopeLe (u i) b) :
    Tendsto (fun i => f (u i)) l (𝓝 (f x)) := by
  have lo := tendsto_const_nhds (x := f x) |>.sub
    ((hu.dist (tendsto_const_nhds (x:=x))).const_mul b)
  have hi := tendsto_const_nhds (x := f x) |>.add
    (((tendsto_const_nhds (x:=x)).dist hu).const_mul b)
  rw [dist_self, mul_zero, sub_zero] at lo
  rw [dist_self, mul_zero, add_zero] at hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
    (fun i => sub_le_comm.mp ((hb i).le hx.mem))
    (fun i => by linarith [hx.le (hb i).mem])

universe u
variable {L : Type u} [CompleteLattice L]

namespace Score

/-- All weak or strong level cuts (and both endpoints). -/
def levelSet (F : Score L) : Set L :=
  {x | x = ⊥ ∨ x = ⊤ ∨ x ∈ range F.ge ∨ x ∈ range F.gt}

variable (F : Score L)

theorem bot_mem_levelSet : ⊥ ∈ F.levelSet := .inl rfl
theorem top_mem_levelSet : ⊤ ∈ F.levelSet := .inr (.inl rfl)
theorem ge_mem_levelSet (t) : F.ge t ∈ F.levelSet := .inr (.inr (.inl (mem_range_self _)))
theorem gt_mem_levelSet (t) : F.gt t ∈ F.levelSet := .inr (.inr (.inr (mem_range_self _)))

end Score

namespace FlagChain

variable {n : ℕ} (C : FlagChain L n)

theorem samples_iff (F) :
    C.Samples F ↔ ∀ k, C.cut k ∈ F.levelSet := Iff.rfl

variable {C} {F G : Score L}

theorem Samples.level (h : C.Samples F) (k) : C.cut k ∈ F.levelSet := h k

theorem Samples.mono (h : C.Samples F) (he : F.levelSet ⊆ G.levelSet) :
    C.Samples G :=
  fun k => he (h k)

theorem samples_two {x : L} (hx : x ∈ F.levelSet) : (two x).Samples F := by
  rw [samples_iff]
  intro k
  fin_cases k
  · exact F.bot_mem_levelSet
  · exact hx
  · exact F.top_mem_levelSet

variable [Ranked L] [CutOK L]

theorem Samples.point_subset (h : C.Samples F) (s) :
    (C.point s).levelSet ⊆ F.levelSet := by
  rintro _ (rfl | rfl | ⟨t,rfl⟩ | ⟨t,rfl⟩)
  · exact F.bot_mem_levelSet
  · exact F.top_mem_levelSet
  · rw [C.ge_point]; exact h _
  · rw [C.gt_point]; exact h _

end FlagChain

variable [Ranked L] [CutOK L]

theorem Score2.approx_levels [Degree.GridAPI.{u}] (F : Score2 L) :
    ∃ u : ℕ → Score2 L, Tendsto u atTop (𝓝 F) ∧
      (∀ n, (u n).FiniteStep) ∧ ∀ n, (u n).levelSet ⊆ F.levelSet := by
  have h : F ∈ closure {G : Score2 L | G.FiniteStep ∧ G.levelSet ⊆ F.levelSet} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_,C,s,-,hc,hd⟩ := Degree.GridAPI.samples_point F hε
    exact ⟨_,⟨C.finiteStep_point _,hc.point_subset _⟩, by rwa [dist_comm]⟩
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp h
  exact ⟨_,ht,fun n => (hu n).1,fun n => (hu n).2⟩

namespace Degree

variable {D : Degree L} (h : D.SlopeFacts) {F G : Score2 L} {b : ℝ}

include h

theorem SlopeFacts.regular_level [EnergyAPI.{u}] (hf : D.potential.Regular F)
    {x} (hx : x ∈ F.levelSet) : D.Regular x := by
  obtain ⟨b,hb⟩ := hf
  have t := (D.ef.grid_finite _).mp (((h.grid_iff F hb.nonneg).mp hb _
    (FlagChain.samples_two hx)).trans_lt ENNReal.ofReal_lt_top)
  exact t 1

theorem SlopeFacts.sublevel (he : G.levelSet ⊆ F.levelSet)
    (hf : D.potential.SlopeLe F b) :
    D.potential.SlopeLe G b :=
  (h.grid_iff G hf.nonneg).mpr fun _ hc => (h.grid_iff F hf.nonneg).mp hf _ (hc.mono he)

/-- Slopes can be tested on finite flags. -/
theorem SlopeFacts.test [GridAPI.{u}]
    (hm : F ∈ D.potential.dom) (hb : 0 ≤ b)
    (test : ∀ Z ∈ D.potential.dom, Z.toScore.FiniteStep →
      D.potential Z - D.potential F ≤ b * dist F Z) :
    D.potential.SlopeLe F b := by
  refine ⟨hm,hb, fun X hx => ?_⟩
  refine le_of_tendsto_of_tendsto
    ((D.potential.tendsto_val_prox_zero hx).sub_const _)
    (tendsto_const_nhds.mul
      (tendsto_const_nhds.dist (D.potential.tendsto_prox_zero hx))) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨s,hs⟩ : D.potential.Regular (D.potential.prox t X) :=
    ⟨_,D.potential.slopeLe_prox ht X⟩
  obtain ⟨u,hu,hv,hk⟩ := Score2.approx_levels (D.potential.prox t X)
  have sl := fun n => h.sublevel (hk n) hs
  exact le_of_tendsto_of_tendsto'
    ((Concave.tendsto_of_slope_band hs hu sl).sub_const _)
    ((tendsto_const_nhds.dist hu).const_mul _)
    (fun n => test _ (sl n).mem (hv n))

end Degree

end OAI.NumberTheory.Langlands
