module

public import OAI.NumberTheory.Langlands.FundamentalCurve.EnoughLocal
public import OAI.NumberTheory.Langlands.TimeGroup.BoxTail
import OAI.NumberTheory.Langlands.ContactBox
import OAI.NumberTheory.Langlands.TimeGroup.Box
import OAI.NumberTheory.Langlands.LieInstance

/-! Wave tails via the local laws. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open TimeGroup

section

variable {K H G : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [Wave K]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [Wave H]
  [Group G] [TopologicalSpace G] [IsCompactLie G]

lemma Wave.Push.boxTail_eq {f : K →ₜ* H} (h : Wave.Push f) (p : H →ₜ* G) (t : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    Wave.omega H (boxTail p t r) = Wave.omega K (boxTail (p.comp f) t r) := by
  have hone : 1 ∉ boxTail p t r := fun hx ↦ hx.2 (by rw [map_one]; exact one_mem_expBox hr)
  rw [← h.omega_eq, mapOffOne_apply (map_continuous _).measurable (measurableSet_boxTail ..) hone]
  rfl

lemma Wave.logTail_of_boxTail [MeasurableSpace G] [BorelSpace G] {p : K →ₜ* G}
    (h : ∀ t, LogCost (fun r ↦ Wave.omega K (boxTail p t r))) :
    LogTail (Wave.omegaOn p) := by
  intro t
  apply (h t).mono
  intro r hr _
  have hm : MeasurableSet ({z : TimeGroup G | |z.1.toAdd| ≤ t} \ expBox r) :=
    measurableSet_boxTail (.id G) t r
  rw [Wave.omegaOn, mapOffOne_apply (map_continuous _).measurable hm
    (fun hz ↦ hz.2 (one_mem_expBox hr.le))]
  exact le_rfl

end

variable [EnoughLocal]

lemma Tower.omega_boxTail {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    (p : T.K →ₜ* G) (t : ℝ) :
    LogCost (fun r ↦ Wave.omega T.K (boxTail p t r)) := by
  rw [← logCost_lambda, WaveContact.lambda_eq_sum]
  exact sum_contact_boxTail p t

theorem haveTails_of : HaveTails where
  tower T _ := ⟨fun _ ↦ Wave.logTail_of_boxTail (Tower.omega_boxTail _)⟩
  level := by
    intro B _ T _ G _ _ _ _ _ m π hm hπ
    let : Wave G := m.toWave
    have hp : Wave.Push π := HaveWave.proj hm hπ
    refine ⟨fun q ↦ Wave.logTail_of_boxTail fun t ↦ ?_⟩
    exact (Tower.omega_boxTail (q.proj.comp π) t).mono
      fun _ hr _ ↦ (hp.boxTail_eq _ _ hr.le).le

end OAI.NumberTheory.Langlands.FundamentalCurve
