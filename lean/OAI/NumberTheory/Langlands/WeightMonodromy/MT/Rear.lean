module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Profiles

/-!
# Exterior ramps
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open Analysis.Langlands.Square Set Filter MeasureTheory

private lemma avoid (z : Face → ℝ) : ∀ᵐ x ∂ω, x.2 ≠ z x.1 := by
  have h : ∀ᵐ t ∂edge, t ∉ range z := by
    unfold edge
    apply (withDensity_absolutelyContinuous ..).ae_le
    rw [mem_ae_iff]
    change (volume.restrict (Icc (-1:ℝ) 1)) (range z)ᶜᶜ = _
    rw [compl_compl]
    exact (finite_range z).measure_zero _
  unfold ω
  apply Measure.ae_smul_measure
  have h' : ∀ᵐ x ∂angles, x.2 ∉ range z :=
    (Measure.quasiMeasurePreserving_snd (μ := Measure.count) (ν := edge)).ae h
  exact h'.mono fun _ hx e => hx ⟨_,e.symm⟩

private lemma bounds {s : Cut} (hs : Region s) (i : Face) :
    ∃ a b, ∀ t ∈ Icc (-1) 1, t ≠ a → t ≠ b → ((i,t) ∈ s ↔ t ∈ Icc a b) := by
  let T := Icc (-1) 1 ∩ {t | (i,t) ∈ s}
  rcases T.eq_empty_or_nonempty with e|hn
  · refine ⟨1,0,fun t ht _ _ => ⟨fun h => ?_,fun h => ?_⟩⟩
    · have : t ∈ T := ⟨ht,h⟩
      simp [e] at this
    · simp at h
  have hl : BddBelow T := ⟨_,fun _ h => h.1.1⟩
  have hu : BddAbove T := ⟨_,fun _ h => h.1.2⟩
  refine ⟨sInf T,sSup T,fun t ht hla hub => ⟨fun h => ?_,fun h => ?_⟩⟩
  · exact ⟨csInf_le hl ⟨ht,h⟩,le_csSup hu ⟨ht,h⟩⟩
  · obtain ⟨_,hx,hlt⟩ := exists_lt_of_csInf_lt hn (lt_of_le_of_ne h.1 hla.symm)
    obtain ⟨_,hy,htu⟩ := exists_lt_of_lt_csSup hn (lt_of_le_of_ne h.2 hub)
    exact ((hs.conn i).out hx hy ⟨hlt.le,htu.le⟩).2

/-- True tap positive off the region and zero within it, a.e. -/
public lemma Region.exterior {s : Cut} (hs : Region s) :
    ∃ p, IsTap p ∧ 0 ≤ p ∧ ∀ᵐ x ∂ω, p x = 0 ↔ x ∈ s := by
  choose a b he using bounds hs
  refine ⟨_, ((IsTap.aff (fun _ => -1) a).sup
    (IsTap.aff (fun _ => 1) (-b))).sup (.const 0), le_sup_right, ?_⟩
  filter_upwards [avoid a, avoid b, ae_arc] with ⟨i,t⟩ ha hb hx
  rw [he i t hx.2 ha hb]
  simp [← sub_eq_add_neg]

end OAI.NumberTheory.Langlands.WeightMonodromy.MT

