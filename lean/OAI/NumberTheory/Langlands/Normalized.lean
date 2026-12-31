module

public import OAI.NumberTheory.Langlands.ScoreLaw

/-!
# Probability-normalized laws and distances

For objects of nonzero rank we sometimes use statistics divided through
by total rank (or its square root, for quadratic distance).

Definitions file.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L]

def nrk (x : L) : ℝ := rk x / rk (⊤ : L)
def nrdist (x y : L) : ℝ := rdist x y / rk (⊤ : L)

namespace Score

open MeasureTheory

variable (F G : Score L)

def nlaw : Measure ℝ := ENNReal.ofReal ((rk (⊤ : L))⁻¹) • F.law
def npairLaw : Measure (ℝ × ℝ) := ENNReal.ofReal ((rk (⊤ : L))⁻¹) • F.pairLaw G

def nmean : ℝ := F.mean / rk (⊤ : L)
def npair : ℝ := F.pair G / rk (⊤ : L)
def nd1 : ℝ := F.d1 G / rk (⊤ : L)
def nd2 : ℝ := F.d2 G / √(rk (⊤ : L))

end OAI.NumberTheory.Langlands.Score
