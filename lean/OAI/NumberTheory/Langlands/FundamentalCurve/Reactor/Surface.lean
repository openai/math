module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.ST.SplitTests
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
open Entangle MeasureTheory
open scoped Matrix.Norms.Elementwise

structure Book where
  mean : Test₂ → ℝ
  call : Test₂ → ℝ → ℝ
  mass : ℝ

namespace Book

def put (b : Book) (U : Test₂) (t : ℝ) := b.call U t - (b.mean U - t*b.mass)

def bill (b : Book) (U : Test₂) (t : ℝ) := b.call U t + b.put U (-t)

end Book

def incomeBook {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (h : Ω → Pay) : Book where
  mean U := ∫ ω, h ω U ∂μ
  call U t := ∫ ω, max (h ω U - t) 0 ∂μ
  mass := μ.real Set.univ

structure Trade (σ : Bool) (p : ℝ) (X Y : Book) (τ : Pay) (nick : ℝ) : Prop where
  nick_nn : 0 ≤ nick
  nick_bound : p * nick ≤ 2 * Y.call (A σ) 0
  traceA : 0 ≤ τ (A σ)
  traceB : Y.mean (B σ) ≤ τ (B σ)
  forward {U} : U ∈ interior ST.K → ∀ ⦃t u⦄, |t| ≤ u →
    X.call U t + τ U ≤ Y.call U t + X.bill U u + 2*u*nick
  backward {U} : U ∈ interior ST.K → ∀ ⦃t u⦄, |t| ≤ u →
    Y.call U t + τ U - Y.mean U ≤ X.call U t + Y.bill U u + 2*u*nick
  capped {t} : |t| ≤ p → X.call (A σ) t ≤ Y.call (A σ) t
  boosted {t} : 0 ≤ t → t ≤ p →
    X.put (B σ) (- (t/2)) ≤ Y.put (B σ) (- (t/2)) + ST.δ * X.bill (y σ) t

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
