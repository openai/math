module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Accuracy
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Msg.Peels

/-!
# Patch hypotheses

Inputs for the short tests of Paper 4. We use discrete peelability
of the message itself: this simplifies and generalizes the Haar
hypotheses of `comp:uniform`. `R` here is the peelable distance, so
one can think of it as (a small constant times) the physical width.

Use `Patch m J R S ε` for an installation and short lattice.
Size budget `S` for log sizes, tolerance `ε`.
The patch API uses output error prescribed by `Accuracy K L ε`
and requires `S ≤ L`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

variable {ι B : Type} [Fintype ι] [AddCommGroup B]
variable {M : Lab finiteKit} {D : ALab finiteKit}

structure PatchMsg (m : Msg ι B M) (R S ε : ℝ) : Prop where
  valid : m.Valid
  pos : 0 < R
  size : 2 ≤ S
  dim : (Nat.card ι : ℝ) ≤ S
  log_msg : Real.log (Nat.card M) ≤ S
  log_ratio (i) : Real.log (R / m.σ i) ≤ S
  log_tol : -Real.log ε ≤ S
  log_step {s} (hs : m.smooth = some s) : -Real.log s.scale.η ≤ S
  peel : m.Peels R ε S


structure PatchMark (σ : ι → ℝ) (J : Mark ι B D) (R ε : ℝ) : Prop where
  mark : J.Valid
  net (x : V ι) : ∃ y ∈ J.J0, ‖x-y.1‖ ≤ R/8
  wide : Wide J.J σ ε

structure Patch (m : Msg ι B M) (J : Mark ι B D) (R S ε : ℝ) : Prop where
  msg : PatchMsg m R S ε
  mark : PatchMark m.σ J R ε

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
