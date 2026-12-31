module

public import OAI.NumberTheory.Langlands.Cabinet
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Float

/-!
# Cabinet floats on an ultralimit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open Voyage

namespace Cabinet.Limit

variable [EN.Env] {p : ℕ} [Fact p.Prime] {Ω : Type} [Finite Ω] [Nonempty Ω]
  {I : Type} {U : UFrame I} {ρ : ℝ} {Cs : I → Cabinet Ω p ρ} {C : Cabinet Ω p ρ}

def rig (l : C.Limit U Cs) : FloatRig U (fun i => (Cs i).signals) C.signals where
  win := l.lim
  surj := l.surj
  pref := l.pref
  layer _ := l.layer _ _
  mark h := by
    obtain ⟨xs, e, hm⟩ := l.mark h
    exact ⟨xs, e, .of_forall hm⟩
  pull := l.pull

end Cabinet.Limit

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
