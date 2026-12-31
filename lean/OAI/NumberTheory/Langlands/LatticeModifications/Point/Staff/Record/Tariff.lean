module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Phonograph

/-! # Hot pie taxes and single-command orders -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Filter _root_.Topology Wall FieldSetup Pie

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} (s : Study l I)

open Garland
namespace Record
variable {s} {t : Deck s} (R : Record t)

abbrev merit (i) := R.chart.score (R.song i)

structure Tax (A P : ℝ) : Prop where
  large : R.w.K ≤ A
  fee (m) : R.K * R.w.K ≤ A * R.χ none m
  order (i j) : i < j → 3 ≤ A * (R.merit i - R.merit j)
  wait : R.η * (R.K * A) ≤ P

structure Check where
  cut : Cut s
  A : ℝ
  i : R.J
  tick : ℝ
  dose : ℝ

variable {R}

lemma Ready.tax (h : R.Ready) :
    ∃ A, ∀ᶠ P in atTop, R.Tax A P := by
  have fee m : ∀ᶠ A in atTop, R.K * R.w.K ≤ A * R.χ none m := by
    simp only [← div_le_iff₀ (h.goal.positive none m)]
    exact eventually_ge_atTop _
  have sep (i j) : ∀ᶠ A in atTop, i < j → 3 ≤ A * (R.merit i - R.merit j) := by
    by_cases lt : i < j
    · simp only [lt, true_implies, ← div_le_iff₀ (sub_pos.mpr (show R.merit j < R.merit i from h.score lt))]
      exact eventually_ge_atTop _
    · exact .of_forall fun _ hij => (lt hij).elim
  obtain ⟨A,hA,fg,sg⟩ := ((eventually_ge_atTop R.w.K).and
    ((eventually_all.mpr fee).and (eventually_all.mpr fun i => eventually_all.mpr (sep i)))).exists
  exact ⟨A,(eventually_ge_atTop _).mono fun _ hp => ⟨hA,fg,sg,hp⟩⟩

lemma Ready.viable (h : R.Ready) (i x) : (R.song i x).Viable :=
  h.voiceReady.tune _ (h.mem i) x

lemma Ready.hot (h : R.Ready) {i} (hi : i ≠ ⊤) : ¬ ∀ x, (R.song i x).Terminal := by
  intro term
  have le : R.song i ≤ R.song ⊤ :=
    fun x => (term x).minimal (h.viable ⊤ x)
  exact (h.score (lt_top_iff_ne_top.mpr hi)).not_ge (R.chart.strict.monotone le)

abbrev Fit (R : Record t) (c : Cut s) (ε : ℝ) :=
  Sewn s R.χ c ε ∧ ∀ k, c.y k ∈ Set.Icc R.L⁻¹ R.L

lemma Ready.fits (h : R.Ready) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ c, R.Fit c ε := by
  have lo k : ∀ᶠ ε in 𝓝[>] (0:ℝ), R.L⁻¹ < (1-ε) * x s k := by
    apply mem_nhdsWithin_of_mem_nhds
    apply ((continuous_const.sub continuous_id').mul continuous_const).continuousAt.eventually
    apply lt_mem_nhds
    simpa using (h.limits.2 k).1
  filter_upwards [eventually_all.mpr lo,sew s h.goal,self_mem_nhdsWithin] with ε hl he hp
  obtain ⟨c,hc⟩ := he
  refine ⟨c,hc,fun k => ?_⟩
  refine ⟨le_trans (hl k).le (hc.openup k).1, le_trans (hc.openup k).2 ?_⟩
  refine le_trans ?_ (h.limits.2 k).2.le
  exact mul_le_of_le_one_left (xpos s k).le (sub_le_self _ (div_nonneg
    (show 0 < ε from hp).le (by norm_num)))


namespace Check

variable (c : Check R)

abbrev order : (dyes s).Order t.b where
  dose := c.dose
  aim := R.song c.i
  tax := c.A * c.tick
  y := c.cut.y

abbrev rack (_ : Unit) := c.order

lemma use : c.order.use = c.cut.y := one_mul _

structure Good (P : ℝ) : Prop where
  tax : R.Tax c.A P
  blend : (dyes s).Blend p R.χ c.cut.y c.cut.m
  limits (k) : c.cut.y k ∈ Set.Icc R.L⁻¹ R.L
  hot : c.i ≠ ⊤
  time : 1 ≤ c.tick
  pos : 0 < c.dose

structure Enough (v : PieSeason) : Prop where
  rich : 1 ≤ v.B
  dose : c.dose ∈ Set.Icc v.B⁻¹ v.B
  tax : c.A * c.tick ≤ v.B

variable {c} {P} (h : c.Good P)

include h

lemma Good.regular (hr : R.Ready) {v} (e : c.Enough v) :
    c.order.Regular R.L v.B ∧ c.order.Focus v.B := by
  have ht : 1 ≤ c.A := hr.law.big.trans h.tax.large
  have hu := (inv_le_one_of_one_le₀ e.rich).trans (one_le_mul_of_one_le_of_one_le ht h.time)
  exact ⟨⟨⟨h.pos.le,hu,e.tax⟩, h.limits, fun _ => ⟨zero_le_one,le_rfl⟩⟩,
    ⟨e.dose.1,rfl,hr.viable _,hr.hot h.hot⟩⟩

end Check
end Record
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
