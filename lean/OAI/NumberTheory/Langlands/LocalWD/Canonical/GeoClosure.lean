module

public import OAI.NumberTheory.Langlands.LocalWD.Realization
public import OAI.NumberTheory.Langlands.LocalWD.Away.Comparison
public import OAI.NumberTheory.Langlands.LocalWD.Away.Parameter
public import OAI.NumberTheory.Langlands.LocalWD.P.Comparison
public import OAI.NumberTheory.Langlands.RingFacts

/-!
# Chosen WD realization (closure)

Import *only* for Closure. With a model of period rings this fixes realization data
in both branches. Here `p` is the coefficient prime.

The recipe (see `Comparison.realization`) chooses a model affording a comparison
frame, for
* the Kummer-tame polynomial ring if residual characteristic is different;
* the semistable period ring if equal.

As totalization it returns zero if required facts (ring rigidity or having a good
parameter, then frame existence) fail. It remains to justify that this gives the
correct realization (in particular frames exist in the relevant cases).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWD.Canonical

open ArithmeticGeometry.Langlands

open Local

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime]

/-- Chosen Kummer system of a uniformizer. -/
def tower : KummerSystem K p :=
  (KummerSystem.exists_system (p := p) _ (uniformizer K).ne_zero).choose

theorem tower_x : (tower K p).x = uniformizer K :=
  (KummerSystem.exists_system (p := p) _ (uniformizer K).ne_zero).choose_spec

private def zero : At K p where
  obj _ := 0
  map _ := 0

variable [PeriodRings] [PeriodRingFacts]

open Classical in
def chosen : At K p :=
  if h : (resChar K).val = p then
    if hr : P.Rigid (pClosure K p h) then (P.comparison _ hr).realization else zero K p
  else
    if hc : Away.IsParameter (Away.parameter (tower K p)) then
      (Away.comparison hc (LocalWeil.toGalois K).toMonoidHom).realization
    else zero K p

scoped instance data : LocalWDData := assemble fun K _ _ _ p _ => chosen K p

variable {K p}

theorem extract_p (h : (resChar K).val = p) (hr : P.Rigid (pClosure K p h)) :
    extract K p = (P.comparison _ hr).realization := by
  change chosen K p = _
  rw [chosen, dite_eq_left h, dite_eq_left hr]

theorem extract_away (h : (resChar K).val ≠ p)
    (hc : Away.IsParameter (Away.parameter (tower K p))) :
    extract K p = (Away.comparison hc (LocalWeil.toGalois K).toMonoidHom).realization := by
  change chosen K p = _
  rw [chosen, dite_eq_right h, dite_eq_left hc]

end OAI.NumberTheory.Langlands.LocalWD.Canonical
