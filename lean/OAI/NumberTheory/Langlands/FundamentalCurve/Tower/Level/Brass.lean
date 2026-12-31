module

public import OAI.NumberTheory.Langlands.Vent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StampToken
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Tint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Chime

/-!
# Sounding the chime into a vent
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

open ArithmeticIntersections Arith TopologicalSpace
variable (v : Vent L J)
variable (s : Compacts L.CompactPt) (i : C_c(L.CompactPt, ℝ) →+ P)

/-- Criterion for unary-leg coupons. `cash`: flows to this grid.
`stamp`: under placement, its chart representative is a bracket for
this unary-leg order (with slack on the common support patch). -/
public structure Brass : Prop where
  cash {X : L.Spool} (x : X.End) :
    X.h.Strict X.h (KEnd.hom x) → v.blow X x ∈ r.cash X
  stamp {X : L.Spool} (u : X.Endˣ) (f : X.End →ₐ[B.k] B.model.R) (hf : X.Placed f)
    (a) (ha : r.pricing a = onOp f (v.blow X u.val))
    {p q m n : C_c(L.CompactPt, ℝ)} :
    Gap s p m → Gap s m n → Gap s n q → 0 ≤ p →
    L.score.Sounds (Units.map f.toMonoidHom u) m n →
    Stamp z.o z.test z.s a (i p) (i q)

variable {r z v s i}
variable [Spot B.R] [L.WindowDepth]

public theorem Brass.supplies (h : Brass r z v s i) (c : L.game.Chime L.score)
    (hm : (r.booth z).m.Valid) :
    v.Supplies (r.booth z).m s i := by
  refine Vent.supplies hm h.cash ?_
  intro p q hpq hp
  obtain ⟨m,h₁,h'⟩ := hpq.middle
  obtain ⟨k,h₂,h₃⟩ := h'.middle
  obtain ⟨-,y,-,hy,-⟩ := c.find h₂ (hp.trans h₁.le)
  obtain ⟨X,u,hx,hu,hw⟩ := Spool.lift_sounds hy
  have hu' : L.Trail X.h X.h p (KEnd.hom u.val) := hu.mono h₁.le
  have hc := h.cash u.val (trail_zero.mp (hu'.mono hp))
  obtain ⟨t,z'⟩ := stamp_token r z (u := Units.map (v.blow X) u) hx hc
    (fun f hf a ha => h.stamp u f hf a ha h₁ h₂ h₃ hp
      ⟨(hf.hue _).mpr hu,(hf.hue _).mpr hw⟩)
  exact ⟨⟨X,_,t,(u⁻¹).val,rfl,hw.mono (neg_le_neg h₃.le)⟩,⟨X,_,z',_,rfl,hu'⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
