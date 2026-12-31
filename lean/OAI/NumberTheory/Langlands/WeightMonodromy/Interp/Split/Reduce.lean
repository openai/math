module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.API
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split.Gather

/-! Characteristic polynomial coefficient reduction to interpolation. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split

open ArithmeticGeometry.Langlands

open Filter Real

variable [PeriodRings] {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Nonempty ι] [Fintype ι] [DecidableEq ι]

omit [Nonempty ι] in
lemma cofinite_good (V : ZpMatRep ℓ (AbsGal ℚ) ι) (h : V.barRep.Geometric) :
    ∀ᶠ p in cofinite, V.barRep.Good (FinPlace.ratEquiv.symm p) := by
  have hn : ∀ᶠ n in cofinite, n ≠ ℓ := by simp
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually hn,
    FinPlace.ratEquiv.symm.injective.tendsto_cofinite.eventually h.finitelyRamified] with p g u
  exact ⟨by rw [FinPlace.p_ratEquiv_symm]; exact g,u⟩

def start (V : ZpMatRep ℓ (AbsGal ℚ) ι)
    (h : V.barRep.Geometric) (e : V.barRep.Effective) : Input ℓ where
  ι := ι
  ρ := V
  geom := h
  eff := e
  good := {p | V.barRep.Good (FinPlace.ratEquiv.symm p)}
  cofinite := cofinite_good V h
  good_place u := u

variable (X : Input ℓ)

def cf (p : Nat.Primes) (n : ℕ) : ℚ_[ℓ] := (X.ρ (fr p)).charpoly.coeff n

abbrev Degrees := Fin (Fintype.card X.ι + 1)

def Lift : Prop :=
  ∀ k : Degrees X, ∃ Y : Input ℓ, ∀ p ∈ X.good,
    cf X p (Fintype.card X.ι - k.val) = (-1)^k.val * Y.s p 1

theorem gather (g : Lift X) (tr : Interpolate) :
    Nice (fun p => {x | p ∈ X.good ∧ x ∈ Set.range (cf X p)}) := by
  choose Y h using g
  apply (Nice.iUnion (fun k => Nice.trace (tr _ (Y k)))).select
  rintro p _ ⟨hp,n,rfl⟩
  by_cases en : n ≤ Fintype.card X.ι
  · let k : Degrees X := ⟨Fintype.card X.ι - n, by omega⟩
    right
    refine ⟨(Y k).s p 1,Set.mem_iUnion.mpr ⟨k,rfl⟩, ?_⟩
    have t := h k p hp
    rw [show Fintype.card X.ι - k.val = n by dsimp [k]; omega] at t
    rw [t]
    rcases Nat.even_or_odd k.val with j|j <;> simp [j.neg_one_pow]
  · left
    rw [cf,Polynomial.coeff_eq_zero_of_natDegree_lt]
    · rfl
    · rw [Matrix.charpoly_natDegree_eq_dim]
      exact lt_of_not_ge en

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split
