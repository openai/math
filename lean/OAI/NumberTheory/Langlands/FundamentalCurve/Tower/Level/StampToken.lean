module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Launch
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Token
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Stamp

/-!
# Making tokens from a stamped ink-unit
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Pairing HeckeLFunctions Align Sites
open scoped Ac CompactlySupported

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K]
variable {L : T.Level} {H : Harmonic L.ground.K} {n : ℕ} {ι J : Type}
variable {D : Display B.k} {P : Type} [AddCommGroup P] [Lattice P]
variable [L.CoreScores] [L.Running]
variable (r : Rack L H n ι J) (z : Dock L H n D P)

public lemma stamp_token {X : L.Spool} {u : (Op J X)ˣ} {p q}
    (hx : X.Pos) (hc : u.val ∈ r.cash X)
    (mark : ∀ f, X.Placed f → ∀ a, r.pricing a = onOp f u.val →
      Stamp z.o z.test z.s a p q) :
    (r.booth z).m.Token u⁻¹ p ∧ (r.booth z).m.Token u (-q) := by
  let m := (r.booth z).m
  refine ⟨Market.token (m := m) hx hc ?_ ?_,Market.token (m := m) hx hc (.refl _) ?_⟩
  · unfold Commute SemiconjBy; simp
  · rintro f hf ⟨a,ha⟩
    rw [inv_inv, ← ha]
    exact (mark f hf a ha).sell
  · rintro f hf ⟨a,ha⟩
    apply (mark f hf a ha).inverse
    rw [ha, ← map_mul,Units.inv_mul,map_one]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
