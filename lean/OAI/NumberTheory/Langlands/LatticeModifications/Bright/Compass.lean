module

public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Piano

/-! # Tester pricing charter (general cone) -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Bright

open DG Probe Lab

variable {ι σ : Type} [Fintype σ] (S : Test ι)

/-- Ruler: an available stencil of specified dimensions, valid throughout
the probe tube. -/
structure Ruler (s : Stencil σ ι) (d : σ → ℕ) : Prop where
  valid : Set.MapsTo s.route upper S.cone.tube
  pencil : Nonempty (S.Pencil d s)

/-- Lines on the stencil: any packets of unit rank. -/
def Lines (s : Stencil σ ι) (l : (σ → ℚ) → S.Packet) :=
  ∀ x, S.rank (l x) = 1 ∧ S.label (l x) = s.label x

variable (M : Metal)

abbrev evaluation (l : (σ → ℚ) → S.Packet) (x : σ → ℚ) :=
  (S.atPacket M.C (l x)).h

/-- The ruler tells the venue prices along the stencil.
More precisely: choose lines; the price there (in the probe tube)
is a genuine probe model (extended to all parameters); it is even
determined by simple view conditions on those evaluations. -/
structure Tells (h : S.Feasible M.C) (s : Stencil σ ι) (d : σ → ℕ) : Prop where
  lines : ∃ l, Lines S s l
  model {l} : Lines S s l →
    ∃ V, Model d (evaluation S M l) M.price V ∧
      ∀ z ∈ upper, (S.venue M.price h).P.price (s.route z) = V z
  unique {l V} : Lines S s l → View d (evaluation S M l) M.price V →
    ∀ z ∈ upper, (S.venue M.price h).P.price (s.route z) = V z


def Coverage : Prop :=
  ∀ z ∈ S.cone.tube, ∃ (σ : Type) (_ : Fintype σ) (s : Stencil σ ι) (d : σ → ℕ),
    Ruler S s d ∧ ∃ w ∈ upper, s.route w = z

/-- Pricing charter for the actual tester venue. -/
structure Compass (b : ℕ) : Prop where
  tester : S.Rich b
  metal : M.Good
  priced : S.Priced M.price b
  cover : Coverage S
  tells {σ : Type} [Fintype σ] {s : Stencil σ ι} {d} :
    Ruler S s d → Tells S M priced.feasible s d

end OAI.NumberTheory.Langlands.LatticeModifications.Bright
