module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Assay
public import OAI.NumberTheory.Langlands.LatticeModifications.Mean
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Relay

/-!
# Reading rules from signals

Unlike relaying via an intermediary recession pressure, we can produce scalar reports
for the assay's **actual** length statistic directly (via comparison on arrays and
scalar capture). With such a Signal we have concise rules for reading off
measurement success, comparison in mean, and rank.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter _root_.MeasureTheory PressureStat _root_.Topology

variable {I : Type} {X : I → Type} {Ω : Type} [MeasurableSpace Ω]
  {U : UFrame I}

structure Meter (x : Assay X Ω) : Prop where
  prob : IsProbabilityMeasure x.prob
  total (b z i) : Integrable (x.total b z i) x.prob
  mono (b) : Monotone (x.total b)
  gap (b c) {u} : 0 ≤ u → ∀ z i,
    x.gap b c u z i = x.total (Assay.mixed b c u) z i - x.total c z i

/-- Length signal, with report value v on each evaluation sequence. -/
abbrev Signal (U : UFrame I) (x : Assay X Ω) (b : Price X) (v : (I → Ω) → ℝ) :=
  Reports U (X := fun _ => Ω) (fun z : x.arrays U.f => x.total b z) v

abbrev dial (U : UFrame I) (x : Assay X Ω) (b : Price X) :=
  seen U (X := fun _ => Ω) (fun z : x.arrays U.f => x.total b z)

namespace Meter

variable {x : Assay X Ω} {b c : Price X} {v w : (I → Ω) → ℝ}
  (m : Meter x) (r : I → Reading Ω)
include m

lemma listener : Nonempty Ω :=
  letI := m.prob
  Measure.nonempty_of_neZero x.prob

lemma statistic :
    ∃ s : I → Statistic Ω,
      (∀ i, (s i).Fair) ∧
      ∀ b z i, x.read (r i) (x.total b z i) = (s i).mean (x.total b z i) := by
  have := m.prob
  let s : Reading Ω → Statistic Ω
    | .eval e => .pin e
    | .total => Statistic.upper x.prob id
  refine ⟨fun i => s (r i), fun i => ?_, fun b z i => ?_⟩
  · dsimp only
    cases r i
    · exact Statistic.pin_fair _
    · exact Statistic.upper_fair _ _
  · dsimp only
    cases r i
    · rfl
    · exact (Statistic.upper_eq x.prob id (m.total ..)).symm

lemma regular (h : Signal U x b v) : x.Regular U.f r b := by
  have := m.listener
  obtain ⟨s, _, read⟩ := m.statistic r
  obtain ⟨arr, sharp⟩ := h.mean_dense s
  choose cst upper lim using arr
  refine ⟨⟨fun _ => .of_forall fun _ => m.total .., fun z => ?_, ?_⟩, fun z => ?_⟩
  · simp only [read, (lim z).limUnder_eq]
    exact lim z
  · simp only [Assay.pressure, read]
    -- only rewrite limUnder at array binder of approaching net
    refine (Tendsto.congr (f₁ := cst) (fun z => (lim z).limUnder_eq.symm) ?_)
    refine tendsto_order.mpr ⟨fun d hd => ?_, fun d hd =>
      .of_forall fun z => (upper z).trans_lt hd⟩
    obtain ⟨z, u, du, tu⟩ := sharp d hd
    filter_upwards [eventually_ge_atTop z] with y zy
    refine du.trans_le (le_of_tendsto_of_tendsto tu (lim y) ?_)
    filter_upwards [h.boxed z, h.boxed y] with i hz hy
    exact (s i).mono hz hy (m.mono b zy i)
  · simp only [Assay.pressure, read, (lim z).limUnder_eq]
    exact upper z

lemma relative (p : x.Regular U.f r b) (q : x.Regular U.f r c)
    (z : ∀ u, x.Regular U.f r (Assay.mixed b c u)) :
    x.Relative U.f r b c :=
  ⟨p, q, z, fun u hu =>
    Assay.Measures.sub _ _ (z u).measures q.measures fun a =>
      .of_forall (m.gap b c hu a)⟩

lemma convex {path : ℝ → Price X} {val : ℝ → (I → Ω) → ℝ}
    (h : ∀ t, Signal U x (path t) (val t))
    (cv : ∀ z e, ConvexOn ℝ Set.univ fun t => dial U x (path t) z e) :
    ConvexOn ℝ Set.univ fun t => x.pressure U.f r (path t) := by
  have := m.listener
  obtain ⟨s, fair, read⟩ := m.statistic r
  simp only [Assay.pressure, read]
  exact convex_pressure h fair cv

variable [U.CI]

lemma transfer (h : Signal U x b v) (k : Signal U x c w) {d : ℝ}
    (le : ∀ e, v e - w e ≤ d) :
    x.pressure U.f r b - x.pressure U.f r c ≤ d := by
  have := m.listener
  obtain ⟨s, _, read⟩ := m.statistic r
  simp only [Assay.pressure, read]
  exact h.transfer s k le

lemma compare (h : Signal U x b v) (k : Signal U x c w)
    (le : v ≤ w) :
    x.pressure U.f r b ≤ x.pressure U.f r c :=
  sub_nonpos.mp (m.transfer r h k fun e => sub_nonpos.mpr (le e))

lemma rank {val : ℝ → (I → Ω) → ℝ}
    (h : ∀ t : ℝ, Signal U x (Assay.mixed b c (-t)) (val t))
    (cv : ∀ z e, ConvexOn ℝ Set.univ fun t => dial U x (Assay.mixed b c (-t)) z e)
    {u D : ℝ} (le : ∀ t, 0 < t → ∀ e, val (-u) e - val (-u-t) e ≤ t * D) :
    x.Rank U.f r b c u D := by
  have sec t ht := m.transfer r (h _) (h _) (le t ht)
  obtain ⟨d, hd, hd'⟩ := rank_bound (m.convex r h cv) sec
  refine ⟨⟨d, hd, hd'.sub_const _⟩, fun t ht => ?_⟩
  simpa only [Assay.difference, sub_sub_sub_cancel_right] using sec t ht

end Meter
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
