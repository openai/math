module

public import OAI.NumberTheory.Langlands.Rack.DeleteAPI.Delete
import OAI.NumberTheory.Langlands.Rack.Dilute.DeleteProof
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.LMS.Centered

/-!
# Removing a spectator: theorem
-/

namespace OAI.NumberTheory.Langlands.Rack

universe u v

public theorem deleteAPI : DeleteAPI.{u, v} := by
  let := transferWorks.{u, v}
  apply Dilute.provesDelete
  intro C _ _ S
  exact {
    zero := fun hx => hx.rk_eq
    add := fun hx y => by
      simpa only [S.mul_zero_zero] using
        (hx.dist_mul_sq_left (S.centered_zero _) y 0).le
  }

end OAI.NumberTheory.Langlands.Rack
