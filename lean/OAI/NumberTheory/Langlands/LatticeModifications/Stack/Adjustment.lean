module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Averaging

/-!
# Scalar comparison after replacing lengths before pressure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Filter Topology PressureStat

variable {I E A B : Type*} {U : UFrame I}

/-- Compare the pressure lengths before passage to supremum and
mean. Includes a possible change of length units. -/
structure Adjust (U : UFrame I) (L : A → I → E → ℝ)
    (L' : B → I → E → ℝ) (α : I → ℝ) (v : ℝ) : Prop where
  pos : 0 < v
  trend : Tendsto α U.f (𝓝 v)
  forward (a : A) : ∃ b : B, ∀ ε > 0, ∀ᶠ i in U.f, ∀ e, |L' b i e - α i * L a i e| ≤ ε
  backward (b : B) : ∃ a : A, ∀ ε > 0, ∀ᶠ i in U.f, ∀ e, |L' b i e - α i * L a i e| ≤ ε

private theorem boxed_dist (m : Statistic E) {f g : E → ℝ} {c ε : ℝ}
    (hf : Boxed f) (hc : 0 ≤ c) (h : ∀ e, |g e - c*f e| ≤ ε) :
    Boxed g ∧ |m.mean g - c * m.mean f| ≤ ε := by
  have hf' := hf.mul hc
  have hg : Boxed g := by
    obtain ⟨a,b,hf⟩ := hf'
    refine ⟨a-ε,b+ε,fun e => ?_⟩
    obtain ⟨hl,hr⟩ := hf e
    have := abs_le.mp (h e)
    exact ⟨by linarith, by linarith⟩
  rw [← m.scale hf hc, abs_sub_le_iff]
  exact ⟨hg, m.sub_le hg hf' (fun e => (abs_sub_le_iff.mp (h e)).1),
    m.sub_le hf' hg (fun e => (abs_sub_le_iff.mp (h e)).2)⟩

variable {L : A → I → E → ℝ} {L' : B → I → E → ℝ} {α : I → ℝ} {v : ℝ}

lemma Adjust.transfer (h : Adjust U L L' α v) {m}
    (r : Regular U L m) :
    Regular U L' m ∧ pressure U L' m = v * pressure U L m := by
  have cmp (a b) (hab : ∀ ε > 0, ∀ᶠ i in U.f, ∀ e, |L' b i e - α i * L a i e| ≤ ε)
      (p : ℝ) (hp : Tendsto (fun i => (m i).mean (L a i)) U.f (𝓝 p)) :
      (∀ᶠ i in U.f, Boxed (L' b i)) ∧ Tendsto (fun i => (m i).mean (L' b i)) U.f (𝓝 (v*p)) := by
    have aux (ε : ℝ) (he : 0 < ε) :
        ∀ᶠ i in U.f, Boxed (L' b i) ∧
          |(m i).mean (L' b i) - α i * (m i).mean (L a i)| ≤ ε := by
      filter_upwards [r.boxed a,h.trend.eventually (le_mem_nhds h.pos),hab ε he] with i hi hc hh
      exact boxed_dist _ hi hc hh
    refine ⟨(aux _ zero_lt_one).mono (fun _ => And.left), Metric.tendsto_nhds.mpr ?_⟩
    intro ε he
    filter_upwards [aux _ (half_pos he),
      Metric.tendsto_nhds.mp (h.trend.mul hp) _ (half_pos he)] with i hi hh
    rw [← add_halves ε]
    exact lt_of_le_of_lt (dist_triangle _ _ _) (add_lt_add_of_le_of_lt
      (by rw [Real.dist_eq]; exact hi.2) hh)
  let t b := limUnder U.f (fun i => (m i).mean (L' b i))
  have le (b) : (∀ᶠ i in U.f, Boxed (L' b i)) ∧
      t b ≤ v * pressure U L m ∧ Tendsto (fun i => (m i).mean (L' b i)) U.f (𝓝 (t b)) := by
    obtain ⟨a,ha⟩ := h.backward b
    obtain ⟨p,hp,lim⟩ := r.reached a
    obtain ⟨box,lim⟩ := cmp a b ha p lim
    rw [show t b = v*p from lim.limUnder_eq]
    exact ⟨box, mul_le_mul_of_nonneg_left hp h.pos.le, lim⟩
  have lt (c) (hc : c < v * pressure U L m) : ∃ b, c < t b := by
    obtain ⟨a,p,hp,lim⟩ := r.sharp _ ((div_lt_iff₀' h.pos).mpr hc)
    obtain ⟨b,hb⟩ := h.forward a
    refine ⟨b, ?_⟩
    rw [show t b = v*p from (cmp a b hb p lim).2.limUnder_eq]
    exact (div_lt_iff₀' h.pos).mp hp
  have eq : pressure U L' m = v * pressure U L m := by
    obtain ⟨b,-⟩ := lt _ (sub_lt_self _ zero_lt_one)
    have lub : IsLUB (Set.range t) (v * pressure U L m) := by
      constructor
      · rintro _ ⟨x,rfl⟩
        exact (le x).2.1
      · intro c ub
        by_contra! hc
        obtain ⟨x,hx⟩ := lt _ hc
        exact hx.not_ge (ub (Set.mem_range_self x))
    exact lub.csSup_eq ⟨_,Set.mem_range_self b⟩
  refine ⟨⟨fun b => (le b).1, fun b => ⟨t b,(le b).2.1.trans_eq eq.symm,(le b).2.2⟩, ?_⟩,eq⟩
  intro c hc
  rw [eq] at hc
  obtain ⟨b,hb⟩ := lt c hc
  exact ⟨b,t b,hb,(le b).2.2⟩

lemma Guarantee.congr {L' : A → I → E → ℝ} {z b g}
    (h : Guarantee U L z b g)
    (eq : ∀ a, ∀ ε > 0, ∀ᶠ i in U.f, ∀ e, |L' a i e - L a i e| ≤ ε) :
    Guarantee U L' z b g := by
  have c (a) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in U.f, ∀ e, |L' a i e - 1 * L a i e| ≤ ε := by
    simpa only [one_mul] using eq a ε he
  have ad : Adjust U L L' (fun _ => 1) 1 :=
    ⟨zero_lt_one, tendsto_const_nhds, fun a => ⟨a,c a⟩, fun a => ⟨a,c a⟩⟩
  refine ⟨h.boxed, fun m => (ad.transfer (h.pressure m)).1, ?_⟩
  intro m
  rw [(ad.transfer (h.pressure m)).2, one_mul]
  exact h.recovery m

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
