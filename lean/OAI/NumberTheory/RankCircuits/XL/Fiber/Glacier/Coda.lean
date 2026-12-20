module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Spec
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Geometry
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Globe
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Needle
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Basin
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

open Glacier

variable [Analytic.Globe]

lemma Glacier.sound (p : Primes) : Sound (Analytic.V p) where
  gal := Analytic.sect_action
  rat a γ hg hb w := by
    have h : a = Duo.rat cyclHat γ := Duo.ext hg hb
    rw [h, Analytic.rat_smul]
  center := Analytic.scalar_V

/-- The local geometry tests from the connected geometry and Globe API. -/
theorem spec [Geometry] : Spec where
  holds p q ne := by
    obtain ⟨_, _, _, h⟩ := Geometry.holds p q ne
    obtain ⟨m⟩ := h.model (Glacier.sound p)
    exact m.limits
