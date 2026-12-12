module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.RankBound

/-!
# Internal MeromorphicJets API gates (§C)

Propositions used to convey collections of lemmas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Metric Filter
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}

structure Current [Fintype ι] [DecidableEq ι] (s : Seed S ι) (P : ι → Port S) : Prop where
  decay : ∃ a > 0, ∃ C > 0, ∀ i j m l,
    ‖s.G P i j m l‖ ≤ C * Real.exp (-a * ((m : ℝ) + l + 1))
  scale (r : ι → ℝ) (i j : ι) (m l : ℕ) :
    s.G (fun k => (P k).add (r k)) i j m l =
      s.G P i j m l * (Real.exp (r i * m + r j * ((l : ℝ) + 1)) : ℂ)
  margin : ∃ b > 0, s.Good (puff P b)
  exists_scope : ∃ t : Scope S, t.Ready s P
  hol_jets {t : Scope S} (ht : t.Ready s P) (p n : ℕ) (x : S) (hx : x ∈ wet P) :
    ∀ i j, HolAt (fun y => s.jets P t p n y i j) x
  kits {t : Scope S} (ht : t.Ready s P) : s.JetKits P t

class Streams : Prop where
  exists_good {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [CompactSpace S] {ι : Type} [Finite ι] {P : ι → Port S}
      (hp : Legal P) : ∃ s : Seed S ι, s.Good P
  current {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [CompactSpace S] {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Port S}
      (hp : Legal P) {s : Seed S ι} (hs : s.Good P) : Current s P
  sluices {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [CompactSpace S] {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι ⊕ ι → Port S}
      (hp : Legal P) {s : Seed S (ι ⊕ ι)} (hs : s.Good P)
      {D : S → ℕ} (hD : Away P D) : s.UniformJetFactorization P D

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
