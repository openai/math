module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Geometry
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Graph

/-! Tape law calculus. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky

open MeasureTheory.Langlands
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {e : Amp} {l : Label K C} {J : Links C}
  {m : ProbabilityMeasure (Tape e K)}
  {s : Set ℤ} {i j : ℤ} {I : Finset ℤ} {f g : Profile K}

lemma Spans.label (h : Spans l J s m) (hi : i ∈ s) :
    m.toMeasure.map (fun t => t.2 i) = haarProb K := by
  change m.toMeasure.map (Prod.snd ∘ lane i) = _
  rw [← Measure.map_map measurable_snd lane_cont.measurable, h.lane_eq _ hi, laneLaw_snd]

lemma Spans.mono (h : Spans l J s m) {t} (ht : t ⊆ s) : Spans l J t m :=
  ⟨fun _ hi => h.lane_eq _ (ht hi), fun _ hi _ hj => h.links _ (ht hi) _ (ht hj)⟩

lemma duet_nonneg : 0 ≤ duet m i j (contact e i j) f g :=
  mul_nonneg e.pos.le (integral_nonneg fun _ =>
    mul_nonneg (mul_nonneg (contact_pos ..).le (f.nonneg _)) (g.nonneg _))

lemma toll_nonneg : 0 ≤ toll m I f g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => duet_nonneg

lemma toll_mono {I'} (h : I ⊆ I') : toll m I f g ≤ toll m I' f g := by
  unfold toll choir
  refine le_trans (Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => duet_nonneg)) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => duet_nonneg)

lemma spans_univ (h : ∀ I : Finset ℤ, Spans l J I m) : Spans l J Set.univ m where
  lane_eq i _ := (h {i}).lane_eq _ (by simp)
  links i _ j _ := (h {i, i+j}).links _ (by simp) _ (by simp)

variable {ι : Type} {F : Filter ι} {u : ι → ProbabilityMeasure (Tape e K)}

lemma spans_limit [F.NeBot] (hu : Tendsto u F (𝓝 m))
    (h : ∀ᶠ k in F, Spans l J s (u k)) : Spans l J s m where
  lane_eq _ hi := weak_map hu lane_cont (h.mono fun _ hk => hk.lane_eq _ hi)
  links i hi j hj := by
    have hc : IsClosed {t : Tape e K | (l.mark (t.2 i), l.mark (t.2 (i+j))) ∈ J.edge j} :=
      (J.closed j).preimage (by fun_prop)
    exact weak_closed hu hc (h.mono fun _ hk => hk.links _ hi _ hj)

lemma toll_limit (hu : Tendsto u F (𝓝 m))
    (h : ∀ᶠ k in F, Spans l J I (u k)) :
    Tendsto (fun k => toll (u k) I f g) F (𝓝 (toll m I f g)) := by
  unfold toll choir duet
  refine tendsto_finsetSum I fun i hi => tendsto_finsetSum I fun j hj =>
    Tendsto.const_mul _ (weak_pair hu lane_cont (h.mono fun _ hk => hk.lane_eq _ hi)
      lane_cont (h.mono fun _ hk => hk.lane_eq _ hj)
      (BM.profile _) (BM.profile _) ?_)
  fun_prop

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
