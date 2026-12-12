module

public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.ProbeSpec
public import OAI.NumberTheory.Transcendence.Eff.Tactic

/-! # Construction and projection on Betti probe data -/

public section

namespace OAI.NumberTheory.Transcendence.Effective
open MumfordTate MumfordTate.M

local macro "DIMS " xs:ident+ ", " t:term : term =>
  xs.foldrM (init := t) fun x t =>
    `(ALL ($x:ident : Type) [ERep $x] [Fintype $x] [DecidableEq $x], $t)

@[effect] lemma can_probe_mk :
    Can (DIMS U F T, ALL B : L.Base,
      INPUT m η b, getE (Probe.mk m η b : Probe B U F T)) := by
  eff_intro U _ _ _ F _ _ _ T _ _ _ B m η b
  eff_change getE m ∧ₑ getE η ∧ₑ getE b
  eff

@[effect] lemma can_probe_data :
    Can (DIMS U F T, ALL B : L.Base, INPUT P : Probe B U F T,
      getE P.mon ∧ₑ getE P.η ∧ₑ getE P.b) := by
  eff_intro U _ _ _ F _ _ _ T _ _ _ B (P,h)
  eff_apply h

end OAI.NumberTheory.Transcendence.Effective
