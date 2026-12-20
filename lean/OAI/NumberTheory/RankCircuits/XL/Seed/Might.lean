module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Trio
public import OAI.NumberTheory.RankCircuits.XL.Gal.GRep
public import OAI.NumberTheory.RankCircuits.XL.Seed.Mirror
public import OAI.NumberTheory.RankCircuits.XL.Seed.Leaf

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open North Gal Filter Topology DirSeries
open scoped Matrix

structure Tiara (r : GRes trio) (R : GQ →* Mat ℂ) : Prop where
  adequate : r.Adequate
  ker (g : GQ) : R g = 1 ↔ r.rho g = 1
  det (g : GQ) : (R g).det = ω ↑(cycl₁ trio g)
  unitarity (g : GQ) : R g * (R g)ᴴ = 1

def Plays (E : Echo) (R : GQ →* Mat ℂ) {m : ℕ} (ν : DirichletCharacter ℂ m) : Prop :=
  ∀ᶠ q : Nat.Primes in cofinite, ∀ k : ℕ+,
    E (q,k) = ν q ^ k.val * (R (loc q (frob q)) ^ k.val).trace

def Regular (A B : ℂ → ℂ) (s : ℂ) : Prop :=
  ∃ f : ℂ → ℂ, AnalyticAt ℂ f s ∧ ∀ᶠ z in 𝓝 s, A z = f z * B z

/-- Meromorphic functional equation to holomorphy, for adequate
octahedral lifts and twists. Interface for XL seed. Proof obligation. -/
class Might : Prop where
  extend {r R} (tiara : Tiara r R)
    {m : ℕ} (m_pos : 0 < m) {ν : DirichletCharacter ℂ m}
    {E : Echo} (nice : E ∈ Echo.organic) (plays : Plays E R ν)
    {N μ A B} (reflected : Reflect E 1 N μ A B)
    (s : ℂ) (right : 1/2 ≤ s.re) :
    Regular A B s
