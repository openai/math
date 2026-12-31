module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Color
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Topology.Metrizable.Urysohn

/-! Lift to the full labels using conditional distributions. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup

open ProbabilityTheory

section

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [MeasurableEq Y]

/-- Lift a random y to x, using one extra uniform. -/
private lemma random_lift {μ : Measure X} [IsProbabilityMeasure μ]
    {p : X → Y} (hp : Measurable p) {ν : Measure Z} [IsProbabilityMeasure ν]
    {y : Z → Y} (hy : Measurable y) (law : ν.map y = μ.map p) :
    ∃ g : Z × unitInterval → X, Measurable g ∧ (ν.prod volume).map g = μ ∧
      ∀ᵐ t ∂ν.prod volume, p (g t) = y t.1 := by
  obtain ⟨f,hf,hm⟩ := (condDistrib id p μ).exists_measurable_map_eq_unitInterval
  let a : Z × unitInterval → Y × unitInterval := Prod.map y id
  let b : Y × unitInterval → Y × X := fun u => (u.1, f u.1 u.2)
  have ha : Measurable a := by unfold a; fun_prop
  have hb : Measurable b := measurable_fst.prodMk hf
  have hc := hp.prodMk measurable_id
  have law' : (ν.prod volume).map a = (μ.map p).prod volume := by
    rw [← law, ← Measure.map_prod_map _ _ hy measurable_id, Measure.map_id]
  have h : (ν.prod volume).map (b ∘ a) = μ.map (fun x => (p x, id x)) := by
    rw [← Measure.map_map hb ha, law', ← compProd_map_condDistrib hp.aemeasurable measurable_id.aemeasurable]
    ext s hs
    rw [Measure.map_apply hb hs, Measure.prod_apply (hb hs), Measure.compProd_apply hs]
    congr 1
    funext z
    have hz : Measurable (f z) := hf.comp measurable_prodMk_left
    rw [← hm, Measure.map_apply hz (measurable_prodMk_left hs)]
    rfl
  refine ⟨Prod.snd ∘ (b ∘ a), measurable_snd.comp (hb.comp ha), ?_, ?_⟩
  · rw [← Measure.map_map measurable_snd (hb.comp ha), h, Measure.map_map measurable_snd hc]
    exact Measure.map_id
  · refine ae_of_ae_map (p := fun x : Y × X => (p ∘ Prod.snd) x = x.1) (hb.comp ha).aemeasurable ?_
    rw [h, ae_map_iff hc.aemeasurable (measurableSet_eq_fun (hp.comp measurable_snd) measurable_fst)]
    exact Eventually.of_forall fun _ => rfl

end

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {l : Label K C} {e A : Amp} {I : Finset ℤ}

def stampTape (l : Label K C) (t : Tape e K) : Tape e C :=
  (t.1, fun i => l.mark (t.2 i))

@[fun_prop] lemma stampTape_cont :
    Continuous (stampTape l : Tape e K → Tape e C) := by unfold stampTape; fun_prop

variable {L : Lens l e A I}

def Bright (L : Lens l e A I) (μ : ProbabilityMeasure (Tape e K)) : Prop :=
  ∀ H, L.long ≤ H → ∀ f g : Page C A, L.fee H (clip l e I f) (clip l e I g) =
    e.val * ∫ t, play I f g (stampTape l t) ∂μ.toMeasure

lemma Color.lift {m} (h : Color L m) :
    ∃ μ, Spans l L.J I μ ∧ Bright L μ := by
  let : PolishSpace (Multiplicative ℝ) := inferInstanceAs (PolishSpace ℝ)
  have : PolishSpace K := by
    let := TopologicalSpace.metrizableSpaceMetric K
    infer_instance
  choose k hk law stamp using fun (i : I) =>
    random_lift l.stamp_cont.measurable lane_cont.measurable (h.marginal i.val i.property)
  let M : Measure (Tape e C × unitInterval) := m.toMeasure.prod volume
  have fst : M.map Prod.fst = m.toMeasure := by simp [M]
  let lift : Tape e C × unitInterval → Tape e K := fun t =>
    (t.1.1, fun i => if hi : i ∈ I then (k ⟨i,hi⟩ t).2 else 1)
  have hl : Measurable lift := by
    refine Measurable.prodMk (by fun_prop) (Measurable.of_eval fun i => ?_)
    by_cases hi : i ∈ I
    · simp only [dite_eq_left hi]
      exact measurable_snd.comp (hk _)
    · simp only [dite_eq_right hi]
      exact measurable_const
  have match_label (i) (hi : i ∈ I) :
      ∀ᵐ t ∂M, l.mark ((lift t).2 i) = t.1.2 i := by
    filter_upwards [stamp ⟨i, hi⟩] with t ht
    simp only [lift, dite_eq_left hi]
    exact congrArg Prod.snd ht
  refine ⟨⟨M.map lift, (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr inferInstance⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    change (M.map lift).map _ = _
    rw [Measure.map_map lane_cont.measurable hl]
    refine Eq.trans (Measure.map_congr ?_) (law ⟨i,hi⟩)
    filter_upwards [stamp ⟨i,hi⟩] with t ht
    have hf := congrArg Prod.fst ht.symm
    exact Prod.ext hf (by simp [lane, lift, show i ∈ I from hi])
  · intro i hi j hj
    change ∀ᵐ t ∂M.map lift, _
    rw [ae_map_iff hl.aemeasurable]
    · have p : ∀ᵐ t ∂M, (t.1.2 i, t.1.2 (i+j)) ∈ L.J.edge j := by
        apply ae_of_ae_map (p := fun t : Tape e C => (t.2 i, t.2 (i+j)) ∈ L.J.edge j)
          measurable_fst.aemeasurable
        rw [fst]
        exact h.links i hi j hj
      filter_upwards [match_label i hi, match_label _ hj, p] with t ht ht' ht''
      rwa [ht, ht']
    · exact ((L.J.closed j).preimage (by fun_prop)).measurableSet
  · intro H hH f g
    change _ = _ * ∫ t, _ ∂(M.map lift)
    rw [integral_map hl.aemeasurable (by fun_prop), h.price H hH, ← fst,
      integral_map measurable_fst.aemeasurable (continuous_play ..).aestronglyMeasurable]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr (fun i : I => match_label _ i.property)] with t ht
    have eq (i : I) : lane i.val (stampTape l (lift t)) = lane i.val t.1 :=
      Prod.ext rfl (ht i)
    simp only [play, eq]
    rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
