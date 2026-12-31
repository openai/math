module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Model
public import OAI.NumberTheory.Langlands.Mean.ToMean

/-!
# Selecting deterministic prices from a thermal

Resample into a new thermal by restriction, preserving admissibility
of raws. In particular use a single deterministic sample per experiment.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

open Filter Topology MeasureTheory

variable {K : Type} [Field K] {A : Row Wires}
  {T : Thermal K}

/-- Thermal resampling from `T`. -/
structure View (T : Thermal K) where
  src : Thermal K
  pull i : src.Sample i → T.Sample i
  tag : src.Tag → T.Tag
  tag_pull i w : tag (src.tag i w) = T.tag i (pull i w)
  tariff i w : src.τ i w = T.τ i (pull i w)
  prices i w : src.p i w = T.p i (pull i w)

namespace View

protected def id (T : Thermal K) : View T :=
  ⟨T, fun _ w => w, fun t => t, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Restrict raw. -/
def raw (V : T.View) (x : T.Raw A) : V.src.Raw A :=
  ⟨fun i t => x.dn i (V.tag t), fun i t => x.up i (V.tag t)⟩

theorem price (V : T.View) (x y : T.Raw A) (r : ℝ) i w :
    V.src.price (V.raw x) (V.raw y) r i w = T.price x y r i (V.pull i w) := by
  simp only [Thermal.price, raw, V.tag_pull, V.prices]

theorem bounded (V : T.View) {x y : T.Raw A} (h : x.Bounded y) :
    (V.raw x).Bounded (V.raw y) := by
  intro J hJ
  obtain ⟨C,hC⟩ := h J hJ
  exact ⟨C,hC.mono fun _ hi w => by rw [V.price]; exact hi _⟩

lemma raw_zero (V : T.View) : V.raw (0 : T.Raw A) = 0 := rfl

theorem good (V : T.View) {x : T.Raw A} (h : x.Good) : (V.raw x).Good where
  supported := h.supported.mono fun _ hi _ => hi _
  partner J hJ ε hε := (h.partner J hJ ε hε).mono fun _ hi w => by
    rw [V.price]; exact hi _
  bounded_dn := by rw [← V.raw_zero]; exact V.bounded h.bounded_dn
  bounded_up := by rw [← V.raw_zero]; exact V.bounded h.bounded_up

end View

/-- A deterministic selection. -/
def select (w : ∀ i, T.Sample i) : T.View where
  src := {
    Tag := T.Tag
    Sample := fun _ => Unit
    μ := fun _ => Measure.dirac ()
    tag := fun i _ => T.tag i (w i)
    measurable_tag := fun _ _ => .of_discrete
    τ := fun i _ => T.τ i (w i)
    p := fun i _ => T.p i (w i)
    measurable_p := fun _ => measurable_const
    side := fun i _ => T.side i _
    law := fun i _ => T.law i _ }
  tag t := t
  pull i _ := w i
  tag_pull _ _ := rfl
  prices _ _ := rfl
  tariff _ _ := rfl

/-- Exponential price per sample. -/
def exponential (T : Thermal K) (x y : T.Raw A) (J : ℝ) (i : Index) (w : T.Sample i) :=
  Real.exp ((T.price x y J i w).toReal / J)

lemma real_price {v : EReal} {C : ℝ}
    (h : v ∈ Set.Icc (↑(-C) : EReal) C) :
    (v.toReal : EReal) = v ∧ |v.toReal| ≤ C := by
  have e := EReal.coe_toReal (h.2.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le h.1).ne'
  exact ⟨e, abs_le.mpr ⟨EReal.coe_le_coe_iff.mp (by rw [e]; exact h.1),
    EReal.coe_le_coe_iff.mp (by rw [e]; exact h.2)⟩⟩

lemma exponential_le {x y : T.Raw A} {J C : ℝ} (hJ : 0 < J) {i w}
    (h : T.price x y J i w ∈ Set.Icc (↑(-C) : EReal) C) :
    |T.exponential x y J i w| ≤ Real.exp (C/J) := by
  rw [exponential, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (abs_le.mp (real_price h).2).2 hJ.le

variable [ThreadAPI]

lemma mean_limit {x y : T.Raw A} (hx : x.Good) (hy : y.Good) {J : ℝ} (hJ : 0 < J) :
    Tendsto (fun i => Mean.byIntegral (T.μ i) (T.exponential x y J i))
      omega.f (𝓝 (T.Q x y J)) := by
  apply (T.rawLaw.tendsto_Q hx hy hJ).congr'
  obtain ⟨C,hC⟩ := T.rawLaw.price_bounded hx hy hJ
  filter_upwards [hC] with i hi
  symm
  apply Mean.byIntegral_apply
  · exact ((T.rawLaw.measurable_price ..).ereal_toReal.div_const _).exp
  · exact .of_abs_le fun w => exponential_le hJ (hi w)

lemma select_limit (w : ∀ i, T.Sample i)
    {x y : T.Raw A} (hx : x.Good) (hy : y.Good) {J : ℝ} (hJ : 0 < J) :
    let V := select w
    Tendsto (fun i => T.exponential x y J i (w i))
      omega.f (𝓝 (V.src.Q (V.raw x) (V.raw y) J)) := by
  intro V
  refine (mean_limit (V.good hx) (V.good hy) hJ).congr (fun i => ?_)
  have eqn v : V.src.exponential (V.raw x) (V.raw y) J i v =
      T.exponential x y J i (w i) := by
    rw [exponential, V.price]; rfl
  rw [funext eqn, Mean.const]

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
