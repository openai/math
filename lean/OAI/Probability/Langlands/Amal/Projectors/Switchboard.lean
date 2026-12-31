module

public import OAI.Probability.Langlands.Amal.BridgeDescent
public import OAI.Probability.Langlands.Amal.Projectors.Billboard
public import OAI.Probability.Langlands.Amal.Projectors.Globe
import OAI.NumberTheory.Langlands.Meter.Cell

/-!
# The label on a billboard, with its measure
-/

noncomputable section

namespace OAI.Probability.Langlands.Amal.Projectors

open NumberTheory.Langlands

open GridSpectrum Meter _root_.MeasureTheory MeasurableSpace

private def allLit (l : List (ℕ × ℕ)) : Set (Square Bool) :=
  {s | ∀ t ∈ l, s ∈ lit t}

private theorem nil : allLit [] = Set.univ := by ext; simp [allLit]
private theorem cons (t l) : allLit (t :: l) = allLit l ∩ lit t := by
  ext; simp [allLit,and_comm]
private theorem meas (l) : MeasurableSet (allLit l) := by
  induction l with
  | nil => rw [nil]; exact .univ
  | cons t l ih => rw [cons]; exact ih.inter (lit_meas _)

private theorem unique (μ ν : Measure (Square Bool)) [IsFiniteMeasure μ]
    (h : ∀ l, μ (allLit l) = ν (allLit l)) : μ = ν := by
  refine ext_of_generate_finite (Set.range allLit) ?_ ?_ ?_ ?_
  · symm
    apply le_antisymm
    · apply generateFrom_le; rintro _ ⟨l,rfl⟩; exact meas l
    · exact lit_gen.ge.trans (generateFrom_mono <| by
        rintro _ ⟨t,rfl⟩; exact ⟨[t], by rw [cons,nil,Set.univ_inter]⟩)
  · rintro _ ⟨l,rfl⟩ _ ⟨k,rfl⟩ _
    exact ⟨l ++ k, by ext; simp [allLit, or_imp, forall_and]⟩
  · rintro _ ⟨l,rfl⟩; exact h l
  · rw [← nil]; exact h []

variable {A B : Ac.{0}}
  [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [LengthComplete A]
  [Tensor B] [Abel B] [Measured B]
  {j : TFun A B} {W : A}

public theorem Billboard.stamp
    {μ : Measure (Square ℝ)} [IsFiniteMeasure μ] {k : ℝ}
    {b : Bridge j (probAll μ k)}
    (P : Billboard b W) :
    ∃ m : Stamp W (Square Bool),
      (∀ t, glow m t = P.lamp t) ∧ m.measure = μ.map (threshold k) := by
  obtain ⟨m,h⟩ := exists_glow P.lamp P.idem P.comm
  refine ⟨m,h,unique _ _ (fun l => ?_)⟩
  have eq : m.proj (allLit l) = (l.map P.lamp).prod := by
    induction l with
    | nil => rw [nil,proj_univ]; rfl
    | cons t l ih =>
      rw [cons,proj_inter _ (meas _) (lit_meas _),ih,List.map_cons,List.prod_cons,
        ← h t,Mor.mul_def]
  rw [Measure.map_apply (measurable_threshold k) (meas l),
    ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, measureReal_apply _ (meas l), (WireSys.ofCategory A).rk_bot, sub_zero,
    ← proj_range, eq]
  change (len A).rk _ = _
  rw [P.law,probAll, ← measureReal_def]
  congr 1
  ext; simp [allLit,lit,threshold]

end OAI.Probability.Langlands.Amal.Projectors
