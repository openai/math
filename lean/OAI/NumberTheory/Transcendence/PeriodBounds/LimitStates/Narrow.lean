module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Scale
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Alphabet

/-! Registers of finite normalized width. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

-- Adapted from Schanuel.Growth.FiniteProduct.
theorem width_fiber_pi [Digit] {J : Type} [Fintype J] (W : J → Type)
    [∀ j, Alphabet (W j)] :
    width (∀ j, W j) = ∑ j, width (W j) := by
  unfold width
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod]
  exact fun j _ => (Nat.cast_pos.mpr (Alphabet.card_pos (W j))).ne'

end OAI.NumberTheory.Transcendence.PeriodBounds

namespace OAI.Analysis.Scale

open OAI.NumberTheory.Transcendence PeriodBounds

open Filter Topology

variable {ι : Type*} (S : Scale ι) {X Y : ι → Type}

/-- Registers of bounded normalized log dimension. -/
class Narrow (X : ι → Type) : Prop where
  bounded : ∃ c : ℝ, ∀ᶠ i in S.U, S.weight i * width (X i) ≤ c

/-- Limit of normalized log dimension. -/
def span (X : ι → Type) : ℝ := (S.eval (fun i => width (X i))).toReal

theorem tendsto_span (X : ι → Type) [h : S.Narrow X] :
    Tendsto (fun i => S.weight i * width (X i)) S.U (𝓝 (S.span X)) := by
  obtain ⟨c,hc⟩ := h.bounded
  apply tendsto_trim_bounded (a := 0) (b := c)
  · rw [map_zero]
    exact S.eval_nonneg (Eventually.of_forall fun _ => width_nonneg _)
  · rw [← trim_const]
    exact trim_mono hc

theorem span_nonneg (X : ι → Type) [S.Narrow X] : 0 ≤ S.span X :=
  ge_of_tendsto' (S.tendsto_span X) fun i => mul_nonneg (S.nonneg i) (width_nonneg _)

theorem narrow_of_tendsto {r : ℝ}
    (h : Tendsto (fun i => S.weight i * width (X i)) S.U (𝓝 r)) : S.Narrow X :=
  ⟨r+1, h.eventually (ge_mem_nhds (lt_add_one _))⟩

theorem narrow_of_width_le [h : S.Narrow Y]
    (w : ∀ᶠ i in S.U, width (X i) ≤ width (Y i)) : S.Narrow X := by
  obtain ⟨c,hc⟩ := h.bounded
  refine ⟨c, ?_⟩
  filter_upwards [w,hc] with i hi hi'
  exact le_trans (mul_le_mul_of_nonneg_left hi (S.nonneg i)) hi'

theorem narrow_of_equiv [S.Narrow X] (e : ∀ i, X i ≃ Y i) : S.Narrow Y :=
  S.narrow_of_width_le (Eventually.of_forall fun i => (width_congr (e i)).ge)

theorem span_equiv (e : ∀ i, X i ≃ Y i) : S.span X = S.span Y :=
  congrArg (fun f => (S.eval f).toReal) (funext fun i => width_congr (e i))

instance : S.Narrow (fun _ => Unit) := by
  exact ⟨0, Eventually.of_forall fun i => by rw [width_subsingleton, mul_zero]⟩

variable [PeriodBounds.Digit] [∀ i, PeriodBounds.Alphabet (X i)]
  [∀ i, PeriodBounds.Alphabet (Y i)] [S.Narrow X]

instance [S.Narrow Y] : S.Narrow (fun i => X i × Y i) :=
  S.narrow_of_tendsto (r := S.span X + S.span Y) (by
    simpa only [PeriodBounds.width_prod, mul_add] using
      (S.tendsto_span X).add (S.tendsto_span Y))

@[simp] theorem span_prod [S.Narrow Y] :
    S.span (fun i => X i × Y i) = S.span X + S.span Y :=
  tendsto_nhds_unique (S.tendsto_span _) (by
    simpa only [PeriodBounds.width_prod, mul_add] using
      (S.tendsto_span X).add (S.tendsto_span Y))

theorem narrow_of_dvd (h : ∀ᶠ i in S.U, Nat.card (Y i) ∣ Nat.card (X i)) : S.Narrow Y :=
  S.narrow_of_width_le (h.mono fun _ hi =>
    Real.log_le_log (Nat.cast_pos.mpr (PeriodBounds.Alphabet.card_pos _))
      (Nat.cast_le.mpr (Nat.le_of_dvd (PeriodBounds.Alphabet.card_pos _) hi)))

instance [∀ i, AddCommGroup (X i)] (K : ∀ i, AddSubgroup (X i)) :
    S.Narrow (fun i => (K i : Type)) :=
  S.narrow_of_dvd (Eventually.of_forall fun i => (K i).card_addSubgroup_dvd_card)

instance [∀ i, AddCommGroup (X i)] (K : ∀ i, AddSubgroup (X i)) :
    S.Narrow (fun i => X i ⧸ K i) :=
  S.narrow_of_dvd (Eventually.of_forall fun i => (K i).card_quotient_dvd_card)

variable {J : Type} (W : J → ι → Type) [∀ j i, PeriodBounds.Alphabet (W j i)]
  [∀ j, S.Narrow (W j)]

theorem tendsto_span_pi [Fintype J] :
    Tendsto (fun i => S.weight i * width (∀ j, W j i)) S.U (𝓝 (∑ j, S.span (W j))) := by
  simp only [PeriodBounds.width_fiber_pi, Finset.mul_sum]
  exact tendsto_finsetSum _ (fun j _ => S.tendsto_span (W j))

instance [Finite J] : S.Narrow (fun i => ∀ j, W j i) :=
  letI := Fintype.ofFinite J
  S.narrow_of_tendsto (S.tendsto_span_pi W)

theorem span_pi [Fintype J] : S.span (fun i => ∀ j, W j i) = ∑ j, S.span (W j) :=
  tendsto_nhds_unique (S.tendsto_span _) (S.tendsto_span_pi W)

end OAI.Analysis.Scale

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Scale

export OAI.Analysis.Scale (Narrow span tendsto_span span_nonneg narrow_of_tendsto
  narrow_of_width_le narrow_of_equiv span_equiv span_prod narrow_of_dvd tendsto_span_pi span_pi)

end OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Scale
