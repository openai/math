module

public import OAI.NumberTheory.ShaFiniteness.Assembly.Guests
public import OAI.NumberTheory.ShaFiniteness.Assembly.Access
public import OAI.NumberTheory.ShaFiniteness.Assembly.Detection
public import OAI.NumberTheory.ShaFiniteness.Initial.Theory

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly

open OAI.NumberTheory.RankCircuits EC Filter

/-- The seed data cannot persist with increasing parameter. All theories are
universally quantified *before* choosing the arithmetic seed output. -/
theorem impossible [TapeTheory] [FlagTheory.{1}] [InitialTheory] [OpsTheory]
    [Tensorization.{3}] [EdgeCollision] [Access] (E : Geo) :
    ∀ᶠ u in large, ¬ SeedOutput E u := by
  -- choose the parameter large enough for the opening
  obtain ⟨C, -, hstart⟩ := InitialTheory.start
  filter_upwards [Param.tendsto_L.eventually (eventually_ge_atTop (1e30 * C)),
    Access.activate E] with u hu hact
  -- fix the arithmetic data and the finite machine parameters
  rintro ⟨K, nf, gal, arena, q, hq⟩
  obtain ⟨sp,sp₁,sp₂⟩ := spectator
  let a : ActData E u := { sp with K, arena }
  obtain ⟨S₀,hmenu,ho⟩ := hstart a.script ⟨arena.imag,sp₁,sp₂⟩ sp.room
  -- choose the bill scheduling fees for all scales, then tensorize
  obtain ⟨ac,hactive⟩ := hact a
  have hi : ∃ m : Requested a.script targetMenu, ∀ q, ac.bill q (here m.val).budget ≤ 1 := by
    refine ⟨⟨S₀,by rw [hmenu]; exact le_top⟩, fun s => ?_⟩
    rw [bill_here]
    exact ac.opening hu ho s
  obtain ⟨m, T, approx⟩ := Tensorization.tensorize
    (OpsTheory.space (D := a.script) a.arena.unram targetMenu_countable)
    ac.bill ac.isFee hi
  -- readiness in that model and contradiction on the same digit
  exact contradiction approx (hactive m.val m.prop T q hq)

end Assembly
end OAI.NumberTheory.ShaFiniteness
