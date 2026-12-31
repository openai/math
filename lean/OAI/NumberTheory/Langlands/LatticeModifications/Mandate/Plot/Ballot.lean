module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Plot
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Joint

/-!
# Plot issuance on every mask of positive mass
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}


namespace Plot

variable {c : Census} {g : Sovereign}

open _root_.MeasureTheory

lemma issueEvery [HaveLocale] {H : Head P} {T : Track H}
    (hp : P.Good) (hh : H.Enough c g.min) (ht : T.Good) (hg : g.Reigns)
    {Ω : Worth.Mask S} (hpΩ : 0 < Worth.mass Ω Ω) :
    ∃ σ, (Plot.mk H T Ω σ).Approved c g := by
  have p := hpΩ
  rw [Worth.mass,inf_idem] at p
  have h : (Ω : Set (Offset S.n K)).Nonempty := by
    by_contra h'
    rw [Set.not_nonempty_iff_eq_empty.mp h',measureReal_empty] at p
    exact lt_irrefl _ p
  let m := (Offset.Haar S.n K S.b).real Ω
  apply issue hp hh ht hg hpΩ h (ν := m⁻¹ • l.fareTrace h Ω)
  have e := l.fareTrace_balanced h (k := Ω) (.refl _)
  exact
    { nonneg := fun f hf => mul_nonneg (inv_nonneg.mpr p.le) (e.nonneg f hf)
      invariant := fun f g j w => congrArg (m⁻¹ * ·) (e.invariant f g j w)
      total := by
        change m⁻¹ * l.fareTrace h Ω 1 = 1
        rw [l.fareTrace_total h (k := Ω) (.refl _)]
        exact inv_mul_cancel₀ p.ne' }

end Plot
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
