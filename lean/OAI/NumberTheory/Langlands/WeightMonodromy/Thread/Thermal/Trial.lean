module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.ThreadRaw

/-! # Trial filter and partner lemmas -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

open Filter Topology

variable {K : Type} [Field K] (T : Thermal K)

def trial : Filter (Σ i, T.Sample i) :=
  comap Sigma.fst omega.f

lemma eventually_trial {P : (Σ i, T.Sample i) → Prop} :
    (∀ᶠ z in T.trial, P z) ↔ ∀ᶠ i in omega.f, ∀ w, P ⟨i,w⟩ := by
  constructor
  · rintro ⟨s,hs,h⟩
    exact mem_of_superset hs fun i hi w => @h ⟨i,w⟩ hi
  · exact fun h => ⟨_,h,fun ⟨_,w⟩ hz => hz w⟩

lemma tendsto_trial : Tendsto Sigma.fst T.trial omega.f :=
  tendsto_comap

instance : T.trial.NeBot :=
  .comap_of_range_mem inferInstance (mem_of_superset univ_mem fun i _ => ⟨⟨i,Classical.ofNonempty⟩,rfl⟩)

variable {T} {A : Row Wires} {x y : T.Raw A}

/-- Normalized price tends to `q` uniformly in the sample. -/
def Prices (T : Thermal K) (x y : T.Raw A) (J q : ℝ) : Prop :=
  Tendsto (fun z => T.price x y J z.1 z.2) T.trial (𝓝 (q : EReal))

variable {J q : ℝ}

lemma prices_iff :
    T.Prices x y J q ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in omega.f, ∀ w,
      T.price x y J i w ∈ Set.Icc (↑(q - ε) : EReal) (↑(q + ε) : EReal) := by
  constructor
  · intro h ε hε
    exact T.eventually_trial.mp (h.eventually (Icc_mem_nhds
      (EReal.coe_lt_coe_iff.mpr <| sub_lt_self q hε)
      (EReal.coe_lt_coe_iff.mpr <| lt_add_of_pos_right q hε)))
  · intro h
    refine tendsto_order.2 ⟨fun a ha => T.eventually_trial.mpr ?_, fun b hb => T.eventually_trial.mpr ?_⟩
    · obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real ha
      filter_upwards [h (q-r) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr'))] with i hi w
      rw [sub_sub_cancel] at hi
      exact hr.trans_le (hi w).1
    · obtain ⟨r, hr', hr⟩ := EReal.exists_between_coe_real hb
      filter_upwards [h (r-q) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr'))] with i hi w
      rw [add_sub_cancel] at hi
      exact (hi w).2.trans_lt hr

lemma Raw.Good.prices_self (hx : x.Good) (hJ : 0 < J) : T.Prices x x J 0 := by
  simpa only [prices_iff, zero_sub, zero_add] using hx.partner J hJ

lemma Raw.bounded_of_prices (h : ∀ J : ℝ, 0 < J → ∃ q, T.Prices x y J q) :
    x.Bounded y := by
  intro J hJ
  obtain ⟨q,hq⟩ := h J hJ
  exact ⟨_,(prices_iff.mp hq 1 one_pos).mono fun _ h w => (h w).2⟩

lemma Raw.good_of_prices (hs : x.Supported)
    (h : ∀ J : ℝ, 0 < J → T.Prices x x J 0)
    (hd : ∀ J : ℝ, 0 < J → ∃ q, T.Prices x 0 J q)
    (hu : ∀ J : ℝ, 0 < J → ∃ q, T.Prices 0 x J q) :
    x.Good := by
  refine ⟨hs, ?_, bounded_of_prices hd, bounded_of_prices hu⟩
  simpa only [prices_iff, zero_sub, zero_add] using h

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
