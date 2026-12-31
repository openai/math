module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Paint

/-!
# A one-hot column bill test

Statement. A single shear A into B: bill computed as if row B now had
the joined columns. Applies where this join (in the relevant depths)
is itself presented by a sheet.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey

open Rates Digit

/-- Row A = `v a`, row B = `v b`. The upper bound of the reference `Z` is as B. -/
def RailLaw : Prop :=
  ∀ {p : Nat.Primes} {ρ ι : Type} [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]
    {v : ρ → Sheet p ι} {s D} {T : ρ → Traj p ι} (_ : ∀ i, (v i).Valid s D (T i))
    {a b : ρ} (_ : a ≠ b) (_ : (v a).Feeds (v b) 1)
    {Z : Sheet p ι} {W} (_ : Z.Valid s D W) (_ : Z.g = (v b).g)
    (_ : ∀ u ∈ slit p,
      let d := D * Real.exp (-u)
      Fr.span d ((v b).T.M u) ⊔ Fr.span d ((v a).T.M u) =
        Fr.span d (Z.T.M u))
    {h : ℝ}, 0 ≤ h → h < D →
    Sheet.bill v (Matrix.transvection b a 1) (fun i => if i = b then h else 0) =
      h * (Fr.height Z.T.M - Fr.height (v b).T.M)

end OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey
