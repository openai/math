module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Ticks and their ultrafilter
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build

open Filter Topology

structure Tick where
  groups : ℕ
  fine : ℕ
  H : ℝ

namespace Tick
def n (i : Tick) := i.groups + 1
def δ (i : Tick) := (1:ℝ) / (i.fine + (1:ℝ))

lemma npos (i : Tick) : 0 < i.n := Nat.succ_pos _
lemma pos (i : Tick) : 0 < i.δ := by unfold δ; positivity

end Tick

def clock : UFrame Tick :=
  ⟨(Ultrafilter.of atTop).bind fun i ↦
    (Ultrafilter.of atTop).bind fun j ↦
      (Ultrafilter.of atTop).map (Tick.mk i j)⟩

/-- Our time filter. -/
abbrev later := clock.f

lemma eventually_later {P : Tick → Prop}
    (h : ∀ᶠ i in atTop, ∀ᶠ j in atTop, ∀ᶠ k in atTop, P ⟨i,j,k⟩) :
    ∀ᶠ i in later, P i := by
  change ∀ᶠ i in (Ultrafilter.of atTop).toFilter, ∀ᶠ j in (Ultrafilter.of atTop).toFilter,
    ∀ᶠ k in (Ultrafilter.of atTop).toFilter, P ⟨i,j,k⟩
  apply (Ultrafilter.of_le _)
  refine h.mono fun _ h ↦ Ultrafilter.of_le _ ?_
  exact h.mono fun _ h ↦ Ultrafilter.of_le _ h

lemma n_large : Tendsto Tick.n later atTop := by
  refine tendsto_atTop.mpr fun m ↦ eventually_later ((eventually_ge_atTop m).mono ?_)
  exact fun _ h ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ h.trans (Nat.le_succ _)

instance : clock.CI := ⟨_, n_large⟩

lemma H_large : Tendsto Tick.H later atTop :=
  tendsto_atTop.mpr fun c ↦ eventually_later
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ eventually_ge_atTop c)

/-- Tick accuracy beats every function of group size. -/
lemma fast (f : ℕ → ℝ) :
    Tendsto (fun i ↦ f i.n * i.δ) later (𝓝 0) := by
  intro s hs
  apply eventually_later
  apply Eventually.of_forall
  intro i
  have l : Tendsto (fun j : ℕ ↦ f (i+1) * (1 / (j + (1:ℝ)))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (f (i+1))
  exact (l.eventually hs).mono fun j h ↦ Eventually.of_forall fun _ ↦ h

lemma fine : Tendsto Tick.δ later (𝓝 0) := by simpa using fast (fun _ ↦ 1)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
