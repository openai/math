module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Pocket
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Expand

/-!
A tariff honors a campaign (single width) at base rate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {S : Script}
  {q : Film l K S}
variable [Serre.Available.{0}] {D : Depot K}
variable {R : Theme I} {x : Years K R} {V : UFrame J} {b : U.Branch (stage V)}

namespace Tariff

abbrev Honors (a : q.Tariff D) (c F : Face) (t : Terrain l y) (w : ℝ) :=
  (q.reseat D c c F t t w).pull (a.fee c F t w) = a.fee c c t w

structure Voucher (a : q.Tariff D) (M : ℝ) (c F : Face) (t : Terrain l y) (w : ℝ) : Prop where
  honors : a.Honors c F t w
  charge : IsCharge (C := (q.terminal D c F t w).C.triCat) (a.fee c F t w)
  funds : (q.terminal D c F t w).Funds (orth c).base M (a.fee c F t w)

open Filter

def Uniform (a : q.Tariff D) (V : UFrame J) (c F : Face) (T : J → Terrain l y) (W : J → ℝ) :
    Prop :=
  ∃ M, ∀ᶠ j in V.f, a.Voucher M c F (T j) (W j)

variable {a : q.Tariff D} {c F : Face} {T : J → Terrain l y} {W : J → ℝ}

lemma Uniform.pocket (h : a.Uniform V c F T W) : a.Pocket V c F T W := by
  obtain ⟨M, h⟩ := h
  exact ⟨h.mono fun _ p => p.charge, M, h.mono fun _ p => p.funds⟩

lemma Uniform.honors (h : a.Uniform V c F T W) : ∀ᶠ j in V.f, a.Honors c F (T j) (W j) := by
  obtain ⟨_, h⟩ := h
  exact h.mono fun _ p => p.honors

end Tariff

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
