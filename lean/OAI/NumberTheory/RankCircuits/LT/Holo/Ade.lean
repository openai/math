module
public import OAI.NumberTheory.RankCircuits.LT.Holo.Halo
public import OAI.NumberTheory.RankCircuits.LT.Base.Ade
public import OAI.NumberTheory.RankCircuits.LT.Amp.Group

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL.Auto

variable {K : Type} [Field K] [NumberField K]

def HoloPeriodic (f : Ade K → ℂ) : Prop :=
  ∀ (a : K) x, f (Ade.diag a + x) = f x

@[no_expose] def holoMean (K : Type) [Field K] [NumberField K] : Amp (Ade K) :=
  Classical.epsilon fun A => A.Holo HoloPeriodic

def Cuspidal (f : GL2 (Ade K) → ℂ) : Prop :=
  ∀ g, holoMean K (fun x => f (GL2.upper x * g)) = 0

lemma holoMean_of_compact
    (hc : ∃ s : Set (Ade K), IsCompact s ∧ ∀ x, ∃ a, x + Ade.diag a ∈ s) :
    (holoMean K).Holo HoloPeriodic := by
  obtain ⟨s, c, h⟩ := hc
  refine Classical.epsilon_spec (Amp.exists_holo s c ?_)
  intro x
  obtain ⟨a, ha⟩ := h x
  refine ⟨_, ha, fun f hf z => ?_⟩
  rw [← add_assoc, add_comm (z+x), hf]
