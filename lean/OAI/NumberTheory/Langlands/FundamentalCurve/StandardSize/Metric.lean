module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.AxisLength
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize.Tree

/-!
# Completeness for endomorphisms
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize

open scoped Ac
open bip

variable {C : Ac} [Abel C] {X Y : C}

private theorem graph_range :
    Set.range (Mor.graph : Mor X Y → _) =
      {S | fst.push S = ⊤} ∩ {S | inr.pull S = ⊥} := by
  ext S
  constructor
  · rintro ⟨f,rfl⟩
    constructor
    · apply top_unique
      intro x _
      exact ⟨pair x (f x), by simp, by simp⟩
    · ext y
      simp [Mor.mem_pull, eq_comm]
  · rintro ⟨(h : fst.push S = _), (h' : inr.pull S = _)⟩
    apply Sb.IsGraph.exists_graph
    intro x
    obtain ⟨p,hp,rfl⟩ : x ∈ fst.push S := by simp [h]
    refine ⟨snd.act p, by simpa, fun y hy => ?_⟩
    have m : y - snd.act p ∈ inr.pull S := by
      have : inr.act (y - snd.act p) = pair (fst.act p) y - p := by
        apply el_ext <;> simp
      rw [Mor.mem_pull, this]
      exact S.sub_mem hy hp
    simpa [h', sub_eq_zero] using m

variable [Measured C]

/-- Metric from graph distance. Local use only. -/
abbrev graphMetric : MetricSpace (Mor X Y) :=
  .induced Mor.graph Mor.graph_injective inferInstance

attribute [local instance] graphMetric

theorem dist_eq (f g : Mor X Y) : dist f g = 2 * (len C).rk (f - g) :=
  Standard.dist_graph f g

theorem complete [LengthComplete C] : CompleteSpace (Mor X Y) := by
  have h : IsUniformInducing (Mor.graph : Mor X Y → _) := ⟨rfl⟩
  apply h.completeSpace
  apply IsClosed.isComplete
  rw [graph_range]
  exact (isClosed_eq fst.continuous_push continuous_const).inter
    (isClosed_eq inr.continuous_pull continuous_const)

end OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize
end
end

/-!
# Counting endomorphism sequences by packing
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize

open CategoryTheory.Langlands

open scoped Ac

attribute [local instance] graphMetric complete

variable {C : Ac} [Abel C] [Measured C] [Tensor C] [TensorMeasured C] [LengthComplete C]

theorem pack_code (X Z : C) (hz : len C Z = 1)
    (h : ∀ n : ℕ, ∃ W Y : C, (n : ℝ) ≤ len C W ∧ 0 < len C Y ∧
      Nonempty (IsoA (bip X W ⊗ₒ Y) Z)) :
    ∃ code : (ℕ → Mor X X) → Mor Z Z, Function.Injective code := by
  apply seq_code
  intro z r hr
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * len C X / r)
  obtain ⟨W,Y,hw,hy,⟨e⟩⟩ := h n
  let g (f : Mor X X) := e.inv ≫ₐ (tRight Y).map (bip.map f (0 : Mor W W)) ≫ₐ e.hom
  have rk (f : Mor X X) : (len C).rk (g f) = len C Y * (len C).rk f := by
    unfold g
    rw [Length.rk_epic_seq _ e.inv_epic, Length.rk_seq_monic _ _ e.hom_monic,
      (tRight_scales Y).rk_mul]
    simp
  refine ⟨fun f => g f + z, len C Y, hy, ?_, ?_⟩
  · intro f
    rw [dist_eq, add_sub_cancel_right, rk]
    have p : len C (bip X W) * len C Y = 1 := by
      rw [← len_tObj, (len C).iso e, hz]
    have q : 2 * (len C).rk f ≤ len C (bip X W) * r := by
      rw [Length.bip]
      calc
        _ ≤ 2 * len C X := by gcongr; exact (len C).rk_le_src _
        _ ≤ n * r := ((div_lt_iff₀ hr).mp hn).le
        _ ≤ _ := by gcongr; linarith [(len C).nonneg X]
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left q hy.le).trans ?_
    rw [← mul_assoc, mul_comm (len C Y), p, one_mul]
  · intro f f'
    have : g (f-f') = g f - g f' := by
      have : bip.map (f-f') (0 : Mor W W) = bip.map f 0 - bip.map f' 0 := by
        apply bip.ext_in <;> simp [Mor.sub_seq, Mor.seq_sub]
      unfold g
      rw [this, AF.map_sub, Mor.sub_seq, Mor.seq_sub]
    rw [dist_eq, dist_eq, add_sub_add_right_eq_sub, ← this, rk, mul_left_comm]

end OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize
end
end
