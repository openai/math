module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Target
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Assembly
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.PlaceDiagram.WildMap

/-!
# From packet target to restriction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

variable {K P : GField} {r : Request K P} {Ω : Type}
  {L : Panel.Law Ω} {C rate : ℝ} (B : Package r C L)

namespace Package

abbrev Gather := Assembly B.kit (B.ladder.step 0)

theorem gather (a : AssemblyThm) : ∃ g : B.Gather, g.Valid r.world L.rate :=
  a _ _ _ L r.world B.kit B.good.flat B.good.tower B.valid

@[implicit_reducible]
def result {g : B.Gather} (h : g.Valid r.world rate) : Result Ω r C rate where
  C := g.C
  D := g.C'
  diagram := g.diagram
  panel := g.panel
  valid := h.valid
  bounded := h.bounded _ B.bounds
  rate_eq := h.rate_eq

theorem result_wild {g : B.Gather} (h : g.Valid r.world rate) :
    (B.result h).Wild := by
  intro v
  rw [← mul_one (r.world.n v)]
  exact (B.wild v).map (h.scales v)

end Package

theorem Target.toWild (t : Target) (a : AssemblyThm) : WildRestrictionThm := by
  obtain ⟨c, hc, t⟩ := t
  refine ⟨c, hc, ?_⟩
  intro K P r hr Ω _ _ rate hrate
  obtain ⟨L, rfl, ⟨B⟩⟩ := t r hr Ω rate hrate
  obtain ⟨g, h⟩ := B.gather a
  exact ⟨_, B.result_wild h⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
