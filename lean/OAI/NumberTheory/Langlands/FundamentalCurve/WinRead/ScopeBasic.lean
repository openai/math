module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Scope.ScopeRead
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.PPTerm.CostTopology

/-!
# Measurability with variable ages
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

open MeasureTheory Filter Topology

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
variable {Ω : Type*} {X : C} {V : C → Type*} {I : Type*}

/-- Trial-value convergence extends to varying inputs. -/
theorem tendsto_val_of_fixed {r : ℝ} {p : Ω → WinRead S}
    {l : Filter Ω} {d : Ω → ℝ} {b : ℝ}
    (hg : ∀ z, (p z).Good (d z))
    (t : PPTrial V I X)
    (x : Ω → ∀ {Y}, V Y → S.pred Y)
    (y : ∀ {Y}, V Y → S.pred Y)
    (a : Ω → I → ℝ) (c : I → ℝ)
    (hd : Tendsto d l (𝓝 b))
    (hx : ∀ ⦃Y⦄ (i : V Y), Tendsto (fun z => x z i) l (𝓝 (y i)))
    (ha : ∀ i, Tendsto (fun z => a z i) l (𝓝 (c i)))
    (hf : Tendsto (fun z => (p z).val t y c) l (𝓝 r)) :
    Tendsto (fun z => (p z).val t (x z) (a z)) l (𝓝 r) := by
  let w z {Y} : V Y ⊕ I → ℝ :=
    Sum.elim (fun i => max (d z) 0 * dist (x z i) (y i))
      (fun i => |a z i - c i| * S.mass Y)
  have hw : Tendsto (fun z => t.cost (w z)) l (𝓝 0) := by
    rw [← t.cost_zero]
    refine t.tendsto_cost ?_
    rintro Y (i|i)
    · simpa only [w, Sum.elim_inl, dist_self, mul_zero] using
        (hd.max (tendsto_const_nhds (x := 0))).mul ((hx i).dist (tendsto_const_nhds (x := y i)))
    · simpa only [w, Sum.elim_inr, sub_self, abs_zero, zero_mul] using
        ((ha i).sub_const (c i)).abs.mul_const (S.mass Y)
  have ht := hw.add (tendsto_iff_dist_tendsto_zero.mp hf)
  rw [add_zero] at ht
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    dist_nonneg) (Eventually.of_forall fun z => (dist_triangle ..).trans
      (add_le_add ?_ le_rfl)) ht)
  rw [Real.dist_eq]
  exact (hg z).abs_val ..

/-- Only finitely many markers matter. -/
theorem finite_markers (t : PPTrial V I X) :
    ∃ s : Finset I, ∀ (p : WinRead S) (x : ∀ {Y}, V Y → S.pred Y)
      (a b : I → ℝ), (∀ i ∈ s, a i = b i) → p.trial t x a = p.trial t x b := by
  classical
  induction t with
  | var i =>
    cases i with
    | inl _ => exact ⟨∅, fun _ _ _ _ _ => rfl⟩
    | inr i =>
      exact ⟨{i}, fun p _ _ _ h => congrArg (fun t => p.mark t _) (h _ (by simp))⟩
  | top | bot => exact ⟨∅, fun _ _ _ _ _ => rfl⟩
  | sup _ _ hu hv | inf _ _ hu hv =>
    obtain ⟨s,h⟩ := hu
    obtain ⟨s',k⟩ := hv
    refine ⟨s ∪ s', fun p x a b e => ?_⟩
    have h' := h p x a b (fun i hi => e i (Finset.mem_union_left _ hi))
    have k' := k p x a b (fun i hi => e i (Finset.mem_union_right _ hi))
    first | rw [trial_sup, trial_sup, h', k'] | rw [trial_inf, trial_inf, h', k']
  | map _ _ h =>
    obtain ⟨s,h⟩ := h
    exact ⟨s, fun p x a b e => by rw [trial_map, trial_map, h p x a b e]⟩
  | pre _ _ h =>
    obtain ⟨s,h⟩ := h
    exact ⟨s, fun p x a b e => by rw [trial_pre, trial_pre, h p x a b e]⟩

variable [MeasurableSpace Ω] {p : Ω → ℝ → WinRead S}

theorem measurable_val
    (hg : ∀ z d, (p z d).Good d)
    (t : PPTrial V I X) (x : ∀ {Y}, V Y → S.pred Y)
    (hc : ∀ z c, Continuous (fun d => (p z d).val t x c))
    (hm : ∀ d c, Measurable (fun z => (p z d).val t x c))
    {d : Ω → ℝ} {a : I → Ω → ℝ}
    (hd : Measurable d) (ha : ∀ i, Measurable (a i)) :
    Measurable (fun z => (p z (d z)).val t x (fun i => a i z)) := by
  classical
  obtain ⟨s, hs⟩ := finite_markers (S := S) t
  let extend (v : ℝ × (s → ℝ)) (i : I) :=
    if hi : i ∈ s then v.2 ⟨i,hi⟩ else 0
  have hext (i : I) : Continuous fun v => extend v i := by
    unfold extend
    by_cases hi : i ∈ s
    · simp only [dite_eq_left hi]
      exact (continuous_apply _).comp continuous_snd
    simp only [dite_eq_right hi]; exact continuous_const
  let u (v : ℝ × (s → ℝ)) (z : Ω) :=
    (p z v.1).val t x (extend v)
  have hu (z) : Continuous fun v => u v z := by
    refine continuous_iff_continuousAt.mpr fun v =>
      tendsto_val_of_fixed (fun w : ℝ × (s → ℝ) => hg z w.1) t (fun _ => x)
        x extend (extend v) (continuous_fst.tendsto v) (fun _ _ => tendsto_const_nhds)
        (fun i => (hext i).tendsto v) ?_
    exact ((hc z _).tendsto _).comp (continuous_fst.tendsto v)
  have h : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable hu (fun v => hm v.1 (extend v))
  let v z := (d z, fun i : s => a i z)
  have hv : Measurable v := hd.prodMk (Measurable.of_eval fun i => ha i)
  suffices (fun z => (p z (d z)).val t x (fun i => a i z)) =
      (Function.uncurry u) ∘ (fun z => (v z, z)) from
    this.symm ▸ h.comp (hv.prodMk measurable_id)
  funext z
  exact congrArg rk (hs (p z (d z)) x _ (extend (v z)) (fun i hi => by
    simp only [extend, v, dite_eq_left hi]))

theorem Scope.of_fixed {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : Ω → ℝ → WinRead S}
    (hl : ∀ z, Lines (p z))
    (hc : ∀ z {X} (t : PPTrial S.pred ℝ X),
      Continuous (fun d => (p z d).val t id id))
    (hm : ∀ d {X} (t : PPTrial S.pred ℝ X),
      Measurable (fun z => (p z d).val t id id)) :
    Scope μ p where
  lines := hl
  val := by
    intro X I t d a hd ha
    refine (measurable_val (fun z => (hl z).good) t id ?_ ?_ hd ha).aestronglyMeasurable
    · intro z c
      simpa only [val_rename] using! hc z (t.rename (Sum.map id c))
    · intro d c
      simpa only [val_rename] using! hm d (t.rename (Sum.map id c))

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
