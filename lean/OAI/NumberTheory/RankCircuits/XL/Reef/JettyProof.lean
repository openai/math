module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Spec
public import OAI.NumberTheory.RankCircuits.XL.Reef.Jetty
public import OAI.NumberTheory.RankCircuits.XL.Reef.Mast
public import OAI.NumberTheory.RankCircuits.XL.Reef.Cruise
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Sparks
public import OAI.NumberTheory.RankCircuits.XL.Sys.Bell

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open Analytic Auto Gal Filter

private lemma puff [Fiber.Spec] (p : Nat.Primes) :
    ∀ᶠ q in cofinite, Tack.Puff p (Sect (V p)) q (Zq q) := by
  filter_upwards [eventually_cofinite_ne p] with q hq
  obtain ⟨b,h⟩ := Fiber.Spec.holds p q hq.symm
  exact ⟨b,Nat.cast_ne_zero.mpr h.pos.ne',fun x hx => by
    rw [Nat.cast_smul_eq_nsmul]; exact h.es x hx⟩

theorem jetty [Geometry] [Ledge] [Germs] [Sparks] [Sys.Bell] [Fiber.Spec] :
    Jetty where
  signal {E} _ P hP {p} hp W hr hi := by
    obtain ⟨c⟩ := Jet.cruise P hP
    obtain ⟨A,ha,_⟩ := Ledge.matchPoly E
    have he := ha p hp W hr
    obtain ⟨r⟩ := hr
    exact (c.braid r).signal hi (Sys.Bell.diagnostic W hp hi)
      he (puff p) scalar_V (Sparks.law p)
