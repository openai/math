module

public import OAI.NumberTheory.Langlands.AF.InRoll
public import OAI.NumberTheory.Langlands.LatticeModifications.Correct
import OAI.NumberTheory.Langlands.DG.Cycle

/-!
# Relit studio
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Studio

open _root_.CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} (U : Studio ι) {H : Heart} (f : AF U.heart.C H.C)

@[instance_reducible]
def relight : Studio ι where
  test := U.test
  heart := H
  seed := U.seed
  roll := U.roll.post f.inRoll

variable {U f}

lemma Valid.relit {L : Lab ι} {k} (u : U.Valid L k)
    (hf : f.Exact) :
    (U.relight f).Valid L k where
  rich := u.rich
  print i := by
    have h := u.print i
    refine ⟨⟨fun a ha => ?_, fun _ _ _ x y hx hy hz => ?_, fun _ _ x y hx hy => ?_⟩, ?_⟩
    · exact (congrArg f.map (h.id ha)).trans (f.map_aid _)
    · exact (congrArg f.map (h.comp x y hx hy hz)).trans (f.map_seq _ _)
    · exact (congrArg f.map (h.add x y hx hy)).trans (f.map_add _ _)
    · intro X hx hc k
      have t := cpx.Eff.mapAF (h.valid X hx hc k) hf
      exact t
  tail := u.tail
  natural := by
    intro _ _ g _ _ x a b c d
    exact (f.map_seq _ _).symm.trans
      ((congrArg f.map (u.natural g x a b c d)).trans (f.map_seq _ _))
  inside := u.inside
  plank := u.plank

end OAI.NumberTheory.Langlands.LatticeModifications.Studio
