module

public import OAI.NumberTheory.Langlands.SightLocal
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Conductor
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Slate

/-!
# Probe tickets at passive row
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open EN

namespace Recorder.Local

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ} {U : LMS.Stage C n}
    {ρ : ℝ} {R : Recorder U ρ} {i : I} [Env] [LiftGeo.SolidAPI]
    {p : ℕ} [Fact p.Prime] (D : R.Local i p)
    {Ω : Type} [Finite Ω] [Nonempty Ω] (Ξ : Type) [Finite Ξ] [Nonempty Ξ]
    {G : Type} (r : Slate G (Probe Ω (p := p))) (s : Shot r.q)
    (c : Conductor s.toSplit (U.L i))

def Ticket : Prop :=
  ∀ h ∈ r.keys, ∀ t ∈ Set.Icc 0 r.N,
    c.Has (A := R.reg.row (.ofFinite (Ω × Ξ)))
      (fun m => (D.cab Ω Ξ).path h (s.x m).val (t*r.w))
      ((D.cab Ω Ξ).path h r.q.c (t*r.v))

end Recorder.Local

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
