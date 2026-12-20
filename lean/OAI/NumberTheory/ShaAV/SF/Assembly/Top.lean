module

public import OAI.NumberTheory.ShaAV.SF.ArenaImpossible
public import OAI.NumberTheory.ShaAV.SF.Assembly.Access
public import OAI.NumberTheory.ShaAV.SF.Edge.Interface
public import OAI.NumberTheory.ShaFiniteness.Initial.Theory
import OAI.NumberTheory.ShaFiniteness.Assembly.Guests
import OAI.NumberTheory.ShaAV.SF.Assembly.Detection


public section

namespace OAI.NumberTheory.ShaFiniteness
namespace Assembly

theorem impossibleV [TapeTheory] [FlagTheory.{1}] [InitialTheory] [OpsTheory]
    [Tensorization.{3}] [EdgeCollisionV] [AccessV] : ArenaTheory := by
  -- choose the parameter large enough for the opening
  obtain ⟨C, -, hstart⟩ := InitialTheory.start
  refine ⟨⟨1e30 * C, ?_⟩⟩
  intro u hu K nf gal arena hasKit q hq
  -- the common arena gives an initial model
  obtain ⟨sp, sp₁, sp₂⟩ := spectator
  let a : ActDataV u := { sp with K, arena }
  obtain ⟨S₀, hmenu, ho⟩ := hstart a.script ⟨arena.imag, sp₁, sp₂⟩ sp.room
  -- choose the bill scheduling fees for all scales, then tensorize
  obtain ⟨kit⟩ := hasKit sp
  obtain ⟨ac, hactive⟩ := AccessV.activate a kit
  have hi : ∃ m : Requested a.script targetMenu, ∀ q, ac.bill q (hereV m.val).budget ≤ 1 := by
    refine ⟨⟨S₀, by rw [hmenu]; exact le_top⟩, fun s => ?_⟩
    rw [bill_hereV]
    exact ac.opening hu ho s
  obtain ⟨m, T, approx⟩ := Tensorization.tensorize
    (OpsTheory.space (D := a.script) a.arena.unram targetMenu_countable)
    ac.bill ac.isFee hi
  -- readiness in that model and contradiction on the same digit
  exact contradictionV approx (hactive m.val m.prop T q hq)

end Assembly
end OAI.NumberTheory.ShaFiniteness
