module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Replay
public import OAI.NumberTheory.Langlands.UltraRealization.RecoveryTheory
import Mathlib.Tactic.FieldSimp

/-!
# Recovery implies replay
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UltraRealization

open Filter
open scoped Topology

variable {ι : Type*} {U : UFrame ι} {X : Type*} {Y : ι → Type*}
  [PseudoMetricSpace X] [∀ i, PseudoMetricSpace (Y i)]
variable {R : UltraRealization U X Y} {x y : X} {u v : ∀ i, Y i}

open BlochKato.HS

private lemma units {c f : ι → ℝ} {r : ℝ}
    (h : Tendsto (fun i => R.scale i ^ 2 * f i - c i) U.f (𝓝 r)) :
    Tendsto (fun i => (f i - c i / R.scale i ^ 2) / (R.scale i)⁻¹ ^ 2) U.f (𝓝 r) := by
  refine h.congr fun i => ?_
  have hp := R.pos i
  field_simp

variable {D : DegreePair X} {E : ∀ i, DegreePair (Y i)} {ch cv : ι → ℝ}

/-- Compatibility of a replay with the underlying realization. -/
structure IsReplay (R : UltraRealization U X Y) (L : Replay U D E) (ch cv : ι → ℝ) : Prop where
  realizes (x : X) : R.Realizes (fun i => L.play i x) x
  r (i) : L.r i = (R.scale i)⁻¹
  horiz (i) : L.ch i = ch i / R.scale i ^ 2
  vert (i) : L.cv i = cv i / R.scale i ^ 2

lemma IsReplay.imits {L : Replay U D E} (h : R.IsReplay L ch cv)
    (hu : R.LiftsPair D E ch cv u x) : L.Imits x u where
  close := by
    simp only [h.r, div_inv_eq_mul]
    simpa only [mul_comm _ (R.scale _)] using (h.realizes x).iff.mp hu.h.realizes
  mem := hu.h.mem.and hu.v.mem
  h := by simp only [h.r, h.horiz]; exact units hu.h.tendsto
  v := by simp only [h.r, h.vert]; exact units hu.v.tendsto

variable [CAT0 X] [CompleteSpace X] [∀ i, CAT0 (Y i)] [∀ i, CompleteSpace (Y i)]

lemma RecoversPair.exists_replay [U.CI] (h : R.RecoversPair D E ch cv) :
    ∃ L : Replay U D E, R.IsReplay L ch cv := by
  have choose (x) : ∃ u, R.Realizes u x ∧ (x ∈ D.dom → R.LiftsPair D E ch cv u x) := by
    by_cases hx : x ∈ D.dom
    · obtain ⟨u, hu⟩ := h.exists_lift hx
      exact ⟨u, hu.h.realizes, fun _ => hu⟩
    · exact ⟨_, R.realizes_rep x, fun hx' => (hx hx').elim⟩
  choose p hp lift using choose
  refine ⟨{
    play := fun i x => p x i
    r := fun i => (R.scale i)⁻¹
    pos := fun i => inv_pos.mpr (R.pos i)
    ch := fun i => ch i / R.scale i ^ 2
    cv := fun i => cv i / R.scale i ^ 2
    sep := ?_
    mem := fun hx => (lift _ hx).h.mem.and (lift _ hx).v.mem
    h := fun hx => units (lift _ hx).h.tendsto
    v := fun hx => units (lift _ hx).v.tendsto
    hM := fun ha x => units (h.h.tendsto_M (hp x) ha)
    vM := fun ha x => units (h.v.tendsto_M (hp x) ha)
    mixM := ?_
  }, hp, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · intro x y
    simpa only [div_inv_eq_mul, mul_comm (dist ..)] using (hp x).tendsto_dist (hp y)
  · intro a b ha hb x
    simpa only [← mul_div_assoc, ← add_div] using units
      ((h.mix ha hb).tendsto_M (hp x) zero_lt_one)

end OAI.NumberTheory.Langlands.UltraRealization
