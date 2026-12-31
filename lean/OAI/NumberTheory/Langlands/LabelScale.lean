module

public import OAI.NumberTheory.Langlands.LabelUltra
public import OAI.NumberTheory.Langlands.LabelFinite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Ultraproduct kit of finite labels with bounded normalized log cardinality

The scale `s.R i` **divides** rank (log size). No divergence or integrality
requirement. `s.Regular X` is the raw bound, on type families directly. We use
the ultrafilter limit `limUnder`; `s.rate A` gives the rate of a limit label.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter Topology

/-- Natural logarithm of the cardinality. Use for finite nonempty types. -/
def logCard (α : Type*) : ℝ := Real.log (Nat.card α)

variable {α β : Type*}

theorem logCard_congr (e : α ≃ β) : logCard α = logCard β :=
  congrArg (fun n : ℕ => Real.log n) (Nat.card_congr e)

lemma logCard_nonneg (α : Type*) : 0 ≤ logCard α := by
  unfold logCard
  cases Nat.card α with
  | zero => simp
  | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)

lemma logCard_eq_zero (α : Type*) [Subsingleton α] : logCard α = 0 := by
  cases isEmpty_or_nonempty α
  · simp [logCard]
  rw [logCard, Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩]
  simp

lemma logCard_le_of_card_le (h : Nat.card α ≤ Nat.card β) : logCard α ≤ logCard β := by
  rcases Nat.eq_zero_or_pos (Nat.card α) with ha | ha
  · simpa [logCard, ha] using logCard_nonneg β
  · exact Real.log_le_log (by positivity) (by exact_mod_cast h)

lemma logCard_le_of_injective [Finite β] {f : α → β} (hf : Function.Injective f) :
    logCard α ≤ logCard β :=
  logCard_le_of_card_le (Nat.card_le_card_of_injective f hf)

lemma logCard_le_of_surjective [Finite α] {f : α → β} (hf : Function.Surjective f) :
    logCard β ≤ logCard α :=
  logCard_le_of_card_le (Nat.card_le_card_of_surjective f hf)

lemma logCard_prod (α β : Type*) [Finite α] [Finite β] [Nonempty α] [Nonempty β] :
    logCard (α × β) = logCard α + logCard β := by
  unfold logCard
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul]
  all_goals norm_cast; exact Nat.card_pos.ne'

/-- Normalization datum for label size. -/
structure LabScale (I : Type) where
  U : UFrame I
  R : I → ℝ
  pos : ∀ i, 0 < R i

namespace LabScale

variable {I : Type} (s : LabScale I)

/-- The normalized log sizes are bounded along the ultrafilter. -/
def Regular (X : I → Type*) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in s.U.f, logCard (X i) / s.R i ≤ C

/-- The normalized log sizes tend to zero. -/
def Tiny (X : I → Type*) : Prop :=
  Tendsto (fun i => logCard (X i) / s.R i) s.U.f (𝓝 0)

variable {s} {X Y : I → Type*}

lemma regular_of_tendsto {c : ℝ}
    (h : Tendsto (fun i => logCard (X i) / s.R i) s.U.f (𝓝 c)) :
    s.Regular X := ⟨_, h.eventually (ge_mem_nhds (lt_add_one c))⟩

lemma Tiny.regular (h : s.Tiny X) : s.Regular X := regular_of_tendsto h

lemma Regular.mono (h : s.Regular X)
    (h' : ∀ᶠ i in s.U.f, logCard (Y i) ≤ logCard (X i)) : s.Regular Y := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [h', hC] with i h₁ h₂
  exact le_trans (div_le_div_of_nonneg_right h₁ (s.pos i).le) h₂

lemma Tiny.mono (h : s.Tiny X)
    (h' : ∀ᶠ i in s.U.f, logCard (Y i) ≤ logCard (X i)) : s.Tiny Y := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun i => div_nonneg (logCard_nonneg _) (s.pos i).le) ?_
  exact h'.mono fun i hi => div_le_div_of_nonneg_right hi (s.pos i).le

lemma Regular.prod (hx : s.Regular X) (hy : s.Regular Y)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)] :
    s.Regular (fun i => X i × Y i) := by
  obtain ⟨C, hc⟩ := hx
  obtain ⟨D, hd⟩ := hy
  refine ⟨C + D, ?_⟩
  filter_upwards [hc, hd] with i hi hj
  rw [logCard_prod, add_div]
  exact add_le_add hi hj

lemma tiny_subsingleton (s : LabScale I) (X : I → Type*) [∀ i, Subsingleton (X i)] :
    s.Tiny X := by
  simpa only [Tiny, logCard_eq_zero, zero_div] using tendsto_const_nhds

variable (s)

/-- Family of all regular finite labels. -/
abbrev family : LabelFamily I where
  U := s.U
  K _ := finiteKit
  ok A := s.Regular (fun i => A i)
  ok_unit := (s.tiny_subsingleton (fun _ => Unit)).regular
  ok_prod h₁ h₂ := Regular.prod h₁ h₂

abbrev kit : LabelKit := s.family.kit

/-- Rate of a label. -/
def rate (A : Lab s.kit) : ℝ := limUnder s.U.f (fun i => logCard (A.seq i) / s.R i)

lemma tendsto_rate (A : Lab s.kit) :
    Tendsto (fun i => logCard (A.seq i) / s.R i) s.U.f (𝓝 (s.rate A)) := by
  obtain ⟨C, hC⟩ : s.Regular (fun i => A.seq i) := A.ok_seq
  let f := fun i => logCard (A.seq i) / s.R i
  have hf : ∀ᶠ i in s.U.f, f i ∈ Set.Icc 0 C :=
    hC.mono fun i hi => ⟨div_nonneg (logCard_nonneg _) (s.pos i).le, hi⟩
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (s.U.ultra.map f)
    (show (s.U.f.map f) ≤ 𝓟 (Set.Icc 0 C) from le_principal_iff.mpr hf)
  change Tendsto f s.U.f (𝓝 x) at hx
  unfold rate
  rw [hx.limUnder_eq]
  exact hx

lemma rate_nonneg (A : Lab s.kit) : 0 ≤ s.rate A :=
  ge_of_tendsto (s.tendsto_rate A)
    (Eventually.of_forall fun i => div_nonneg (logCard_nonneg _) (s.pos i).le)

lemma rate_eq_zero_iff (A : Lab s.kit) :
    s.rate A = 0 ↔ s.Tiny (fun i => A.seq i) := by
  constructor
  · intro h
    simpa only [h, Tiny] using s.tendsto_rate A
  · exact tendsto_nhds_unique (s.tendsto_rate A)

lemma rate_prod (A B : Lab s.kit) :
    s.rate (A.prod B) = s.rate A + s.rate B := by
  refine tendsto_nhds_unique (s.tendsto_rate _) ?_
  change Tendsto (fun i => logCard (A.seq i × B.seq i) / s.R i) _ _
  simpa only [logCard_prod, add_div] using (s.tendsto_rate A).add (s.tendsto_rate B)

end LabScale
end OAI.NumberTheory.Langlands
