module

public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.PriceSlice
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Basic
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.PrescribedPhase

/-!
# Interpolation on a torus

*p-adic Schanuel* Lemma 8.3. Price in exponential units.

* One-format slice of a price.
* Any pole-bounded series with individual terms bounded on a larger polydisk.
* All exponents, all powers (even zero), explicit uniform loss.
* Any price-contracting output, such as a local coordinate projection.
* At p, any choice of lists, filters and order. Arbitrary rotations,
  extra unused variables, positive powers.

TR statement module.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open Puiseux Tensor Filter Topology

variable {K X J : Type} [NormedField K] [Fintype J]

/-- After shifting by any monomial, individual terms bounded at each point of
an open polydisk with polyradius > 1. We only ask this off the coordinate
hyperplanes; thus it doesn't matter which monomial. -/
def Broad (F : X → Puiseux J K) : Prop :=
  ∃ (R : J → ℝ) (m : J → ℤ), (∀ j, 1 < R j) ∧
    ∀ (x : X) (z : J → K), (∀ j, z j ≠ 0) → (∀ j, ‖z j‖ < R j) →
      BddAbove (Set.range fun i => ‖(F x).coeff i * mon z (i + m)‖)

def sample (F : X → Puiseux J K) (z : J → K) (x : X) : K :=
  Puiseux.eval (.id K) z (F x)

structure Captures [Fintype X] (F : X → Puiseux J K) (P : ModelSequence K X) (M : ℝ) : Prop where
  defined (z : J → K) (hz : ∀ j, ‖z j‖ = 1) (x) :
    Absolute (.id K) z (F x)
  sup : IsLUB ((fun z => P.fee (sample F z)) '' {z | ∀ j, ‖z j‖ = 1}) M
  positive : F ≠ 0 → 0 < M
  extract (l : ℕ) {Y : Type} (pOut : (Y → K) → ℝ)
    (Q : (((Fin l → X) → K) → Y → K)) (h : ∀ x, pOut (Q x) ≤ P.cost l x) (i : J → ℤ) :
      pOut (Q (fun x => (tpow F l x).coeff i)) ≤ ((l : ℝ) + 1) ^ P.loss * M ^ l

def Attains {p : ℕ} [Fact p.Prime] (F : X → Puiseux J ℂ_[p]) (P : ModelSequence ℂ_[p] X) (M : ℝ) : Prop :=
  ∀ (s : ℕ → Spur p) (b : ℕ) (slot : J ↪ Fin b) (e : J → ℕ+) (v : J → ℂ_[p]),
    (∀ j, ‖v j‖ = 1) →
    Tendsto (fun a => P.fee (sample F fun j => v j * jet s a (slot j) ^ (e j : ℕ)))
      (spurUF s b) (𝓝 M)

/-- *p-adic Schanuel* Lemma 8.3 -/
structure TorusCapture : Prop where
  infinity {X J : Type} [Fintype X] [Fintype J] (F : X → Puiseux J ℂ) (P : ModelSequence ℂ X)
    (h : Broad F) : ∃ M, Captures F P M
  finite (p : ℕ) [Fact p.Prime] {X J : Type} [Fintype X] [Fintype J]
    (F : X → Puiseux J ℂ_[p]) (P : ModelSequence ℂ_[p] X)
    (h : Broad F) : ∃ M, Captures F P M ∧ Attains F P M

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
