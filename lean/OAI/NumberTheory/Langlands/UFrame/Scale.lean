module

public import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
public import OAI.NumberTheory.Langlands.Ac.Rescale

/-!
# Ultralimit normalizing by factors k

A version of `U.ranked`, scaling the length `len (C i)` by `k i` at each term.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter
open scoped Topology

universe u v

variable {I : Type u} (U : UFrame I) (k : I → ℝ) (hk : ∀ i, 0 < k i)
  (C : I → Ac.{v}) [∀ i, Abel (C i)] [∀ i, Measured (C i)]

/-- Bounded scaled-length sequences. -/
def rankScale : ULPlan U C :=
  U.ranked (fun i => (C i).rescale (k i) (hk i))

theorem rankScale_ok (X : ∀ i, C i) :
    (U.rankScale k hk C).ok X ↔ ∃ b, ∀ᶠ i in U.f, k i * len (C i) (X i) ≤ b := .rfl

theorem rankScale_weight (i : I) (X : C i) :
    (U.rankScale k hk C).weight i X = ENNReal.ofReal (k i * len (C i) X) := rfl

instance : (U.rankScale k hk C).FiniteMass := inferInstanceAs
  (U.ranked (fun i => (C i).rescale (k i) (hk i))).FiniteMass

variable [Serre.Available.{max u v}]

local notation "P" => U.rankScale k hk C
local notation "c" => (fun i => Ac.rescale (C i) (k i) (hk i))

theorem rankScale_len (X : (P).cat) :
    Tendsto (fun i => k i * len (C i) (X.rep i)) U.f (𝓝 (len (P).cat X)) :=
  U.ranked_transfers c X

theorem rankScale_sb (X : (P).cat) (s : ∀ i, Sb (X.rep i)) :
    Tendsto (fun i => k i * (len (C i)).sb (s i)) U.f
      (𝓝 ((len (P).cat).sb ((P).sub X s))) :=
  (U.ranked_transfers c).sb X s

theorem rankScale_rk (X Y : (P).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    Tendsto (fun i => k i * (len (C i)).rk (f i)) U.f
      (𝓝 ((len (P).cat).rk ((P).map X Y f))) :=
  (U.ranked_transfers c).rk X Y f

theorem rankScale_sbDist (X : (P).cat) (s t : ∀ i, Sb (X.rep i)) :
    Tendsto (fun i => k i * (len (C i)).sbDist (s i) (t i)) U.f
      (𝓝 ((len (P).cat).sbDist ((P).sub X s) ((P).sub X t))) := by
  rw [Length.sbDist, ← ULPlan.sub_sup, ← ULPlan.sub_inf]
  simp only [Length.sbDist, mul_sub]
  exact (U.rankScale_sb k hk C X _).sub (U.rankScale_sb k hk C X _)

end OAI.NumberTheory.Langlands.UFrame
