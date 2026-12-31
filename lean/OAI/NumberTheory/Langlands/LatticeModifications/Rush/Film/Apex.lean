module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Post

/-!
# Carrying a Finale to the mountain top
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush

set_option autoImplicit false
open Supply Travel Emission Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {K : Ac.{0}} [Tensor K] {s : Script} {q : Film l K s}
    {d₀ : ℕ → ℕ} {f : Face} {T : J → Terrain l y} {W : J → ℝ}
    {d : q.Dials} {γ γ' : TempoBand (stage V)}

variable [Serre.Available.{0}]
  {R : Theme I} {x : Years K R} {z : x.Buttons} {β : TempoBand U} {A : R.Patch}
  {b : U.Branch (stage V)} {σ : Shift x b (q.finalYears W)} {fare : Face → ℝ}

lemma Film.Finale.trim
    (h : q.Finale β γ z d d₀ A f T W σ fare)
    (le : γ' ≤ γ)
    (time : γ'.time (finalTempo V))
    (roll : ∀ t, β.time t → γ'.time (t.roll b)) :
    q.Finale β γ' z d d₀ A f T W σ fare where
  sunrise := h.sunrise
  active :=
    { h.active with
      sunrise := {
        nonempty := h.active.sunrise.nonempty
        flux := h.active.sunrise.flux
        can := fun a => h.active.sunrise.can (a.widen le)
        age := fun a => h.active.sunrise.age (a.widen le)
      }
      time := time }
  ignited := h.ignited
  lets :=
    { passage := h.lets.passage
      rate := fun a _ b => h.lets.rate a (b.widen le) }
  rolls := roll _
  le := h.le

open ArithmeticShtukas.Mountain

abbrev Film.finalRidge (q : Film l K s) (V : UFrame J) (f : Face)
    (T : J → Terrain l y) : Ridge (s.theme (StageIdx J)) (stage V) :=
  let i := q.finalPad V f T
  ⟨i.tempo, i.name, i.data⟩

lemma Film.Finale.exists_route [Theme.GrowLaw] [CableKit]
    (h : q.Finale β γ z d d₀ A f T W σ fare)
    {p : Pack R U} (ok : p.Ok β A f) :
    ∃ r : Route f (q.finalRidge V f T), r.Fits b β γ A (q.finalPatch T) σ.cable p := by
  have pad := h.active.pad (le_refl f)
  exact Route.exists_fits ok
    h.ignited.stable.works (h.lets.passage (over h.sunrise.nonempty ok.toLayout))
    (apt_of _ pad.in_time pad.2)
    (fun i hi => ⟨h.rolls (ok.time i hi), h.le (ok.time i hi)⟩)
    (can h.active.sunrise)

end OAI.NumberTheory.Langlands.LatticeModifications.Rush
