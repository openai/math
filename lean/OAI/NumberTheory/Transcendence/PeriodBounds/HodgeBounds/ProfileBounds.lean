module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.MarkedLines
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.BlockProfile
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DigitIndices
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Chop

/-!
# H-norm consequence syntax

`ProfileBounds`: the state field satisfies the Hnorm profile in quantitative form,
asymptotic with uniformity. Also UL/macroscopic application.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Arena LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter _root_.Topology

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}

/-- Point bounded, clearance at least exp(-D k) from holes. -/
structure MarkedLines.Admits (P : MarkedLines T) (D k : ℝ) (x : P.Y) : Prop where
  small : ‖P.z x‖ ≤ D
  ball : Metric.ball (P.z x) (Real.exp (-D*k)) ⊆ P.U (P.base x)

lemma MarkedLines.Admits.mono {D k : ℝ} {x : P.Y} (h : P.Admits D k x)
    {D' : ℝ} (hk : 0 ≤ k) (d : D ≤ D') : P.Admits D' k x :=
  ⟨h.small.trans d, (Metric.ball_subset_ball (by gcongr)).trans h.ball⟩

variable [Digit] {α : Type}

abbrev Keys (I : Type) (K : Region) := I × Bool → Word K

abbrev Bank (B : Batch α) (P : MarkedLines T) (I : Type) :=
  ∀ (j : α) (K : Region), P.Y → B.arena j (Keys I K)

variable {B : Batch α} {I : Type}

def Bank.raw (f : Bank B P I) (K : α → Region) (x : α → P.Y) :
    Raw B (fun j => Keys I (K j)) :=
  fun j => f j (K j) (x j)

variable [Finite I]

def ProfileBounds (k : LogScale B.U) (t : Therm) (f : Bank B P I) : Prop :=
  ∀ {s : Set T}, IsCompact s →
  ∀ D : ℝ, ∃ u ∈ 𝓝ˢ s,
    ∀ ε > (0 : ℝ),
    ∀ᶠ j in B.U, ∀ (K : Region), width (Keys I K) ≤ D * Real.log (k.height j) →
    ∀ x, P.base x ∈ u → P.Admits D (k.height j) x →
      Payout t (f j K x) (width (Keys I (K.high 0))) (ε * Real.log (k.height j))

theorem ProfileBounds.scored [Facts] {k : LogScale B.U} (tr : B.Trace k)
    {f : Bank B P I} {t : Therm} (hf : ProfileBounds k t f)
    {s : Set T} (hs : IsCompact s) {D : ℝ}
    {x : α → P.Y} (hb : Tendsto (fun j => P.base (x j)) B.U (𝓝ˢ s))
    (ha : ∀ᶠ j in B.U, P.Admits D (k.height j) (x j))
    {K : α → Region} (hn : B.Narrow (fun j => Keys I (K j)))
    {y : Obj B (fun j => Keys I (K j))}
    (hy : (f.raw K x).Shows y) :
    Scored t y (fun j => Keys I ((K j).low 0)) (fun j => Keys I ((K j).high 0)) := by
  apply scored_of_payout (.of_forall tr.weight_log) hy (fun j => (K j).chop (I × Bool) 0)
  intro ε he
  obtain ⟨⟨d,hd⟩⟩ := hn
  obtain ⟨u,hu,h⟩ := hf hs (max D d)
  filter_upwards [h ε he, hd, hb hu, ha] with j pay hj hj' adm
  refine pay (K j) ?_ _ hj' (adm.mono (tr.pos j).le (le_max_left ..))
  rw [tr.weight, inv_mul_le_iff₀ (tr.log_pos j), mul_comm] at hj
  exact hj.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (tr.log_pos j).le)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
