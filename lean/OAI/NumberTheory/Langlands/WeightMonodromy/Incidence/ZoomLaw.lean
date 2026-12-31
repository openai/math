module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Harbor

/-!
# High-resolution far incidence

Predicate interface. Resolution parameter D: permit a larger mesh
count by a factor D on **logarithmic** scale, if stronger fit
conditions by the **same** factor D. This is designed for tracking
very high frequencies.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Real Restr _root_.Filter Packets

variable {V L A ι κ : Type}

structure Scale.DeepLow (s : Scale) (D : ℝ) (Q : Meshed L ι) : Prop where
  low : s.Low Q.toSide
  deep : D * (Q.lowOrd s.d)^2 * exp Q.I.hi ≤ s.τ * s.vol
  quality : Q.Quality (s.R * D) s.η

structure Scale.DeepHigh (s : Scale) (D : ℝ) (Q : Meshed L ι) : Prop where
  high : s.High Q.toSide
  deep : D * (Q.highOrd s.H)^2 * exp Q.I.hi ≤ s.τ * s.vol
  quality : Q.Quality (s.R * D) s.η

structure Route.Deep (P : Route V L) (D : ℝ) (Q : Meshed L ι) (U : Meshed L κ) : Prop where
  low : P.DeepLow D Q
  high : P.DeepHigh D U
  cut : P.LowCut Q U

namespace Packets

variable {K : GField} {C : Ac.{0}} (v : Venue K V A C)
variable [Fintype V] [Fintype A] [Abel C] [Measured C]

/-- High resolution at a given scale. -/
structure Resolution (reg : Finset K.G → Prop) (p : Scale) (D : ℝ) : Prop where
  left {x a} (hx : width x = p.H) (ha : v.world.degree a = p.d)
      {ι κ : Type} [Fintype ι] [Fintype κ]
      {Q : Meshed K.G ι} {U : Meshed K.G κ} :
    (v.route p).Deep D Q U → reg U.S →
    Balanced (len C).sb ((v.atlas p x a).low Q) (Q.lowMass p.vol) (p.ε * p.vol)
  graph {x a} (hx : width x = p.H) (ha : v.world.degree a = p.d)
      {J : Type} [Fintype J] [Nonempty J]
      {idx : J → Type} [∀ j, Fintype (idx j)]
      {ι κ : Type} [Fintype ι] [Fintype κ] {ε b : ℝ}
      (Q : ∀ j, Meshed K.G (idx j)) {U : Meshed K.G ι} {U' : Meshed K.G κ} :
    6 * p.ε ≤ ε → ε ≤ 1 → Fintype.card J ≤ b →
    Disjoint U.region U'.region →
    (∀ j, (v.route p).Deep D (Q j) U) → (∀ j, (v.route p).Deep D (Q j) U') →
    reg U.S → reg U'.S →
    RankMotion.Graph ε b (fun j : Σ j, (Q j).Vert => (v.atlas p x a).low (Q j.1) j.2)
      (fun j => (v.route p).lowProb (Q j.1) U j.2)

  low_rate {ι κ : Type} [Fintype ι] [Fintype κ] {bad T}
      {Q : Meshed K.G ι} {U : Meshed K.G κ} (h : (v.route p).Deep D Q U)
      {tag} (t : (v.route p).Ticket Q U tag) (s : (v.route p).Screen bad T)
      (r : reg U.S) (he : p.ε ≤ 1 / 2)
      (all : ∀ g, g ∈ U.S) (z) :
    ∃ r : ℝ, |r - U.horiz⁻¹| ≤ 8 * p.ε / U.horiz ∧
      ∀ q : FinPlace ℚ, log q.q ∈ Set.Icc (T/2) (2*T) →
        (Q.seg z).lo - log q.q ∈ U.I →
        ∑ i, ({q} : Set _).indicator (fun _ => (v.route p).lowProb Q U z i) (tag (z,i)) =
          r * weight q

def Reinforced (reg : Finset K.G → Prop) (R : ℝ) : Prop :=
  ∀ ⦃p : Scale⦄, p.R = R → p.Valid → ∀ D, 1 ≤ D → D ≤ exp R → Resolution v reg p D

/-- Strengthened get_harbor. -/
def ZoomLaw : Prop :=
  ∀ bad : Set (FinPlace ℚ), bad.Finite →
    ∀ᶠ T in atTop, ∀ R, T ^ 2 ≤ R → ∀ K : GField,
      (∀ p : FinPlace ℚ, p ∉ bad → p.Unram K) → log (NumberField.rootDiscr K) ≤ R →
      ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ), 0 < rate →
        ∃ h : Harbor K bad T R Ω rate, Reinforced h.venue (RegularSet K R) R

end Packets
end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
