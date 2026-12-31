module

public import OAI.NumberTheory.Langlands.SparseDefs
public import OAI.Combinatorics.Langlands.DigitLoss
public import OAI.NumberTheory.Langlands.Body
public import OAI.NumberTheory.Langlands.Reading.Coset

/-!
# Readings hiding bodies

Definitions interfacing the two-chain page theorem. Compared with *constituents* J.2
and the body arguments in *jordan* (two-chain splitting), *graded-flags*, etc., we
formulate this at a single stage and for arbitrary chain lengths, giving cost bounds
explicitly in terms of the lengths. We don't single out the copies in repeated-word
applications: here the alphabet is just any finite abelian group.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands

variable {W : Type} [AddCommGroup W]

/-- In-cell differences (union over all cells). -/
def Reading.diff (r : Reading W) : Body W where
  carrier := {w | ∃ x y, r.part.same x y ∧ x - y = w}
  zero_mem' := ⟨0,0,Partn.refl .., sub_self _⟩
  neg_mem' := by
    rintro _ ⟨x,y,h,rfl⟩
    exact ⟨y,x,h.symm,(neg_sub ..).symm⟩

/-- Cost to hide `A`: measure log-size change when adding the body to the in-cell
differences, relative both to body and to cell. -/
def Reading.hideCost (r : Reading W) (A : Body W) : ℝ :=
  r.diff.drift A + ((r.diff + A).vol - r.hidden)

/-- A reading hiding `A` with minimal cost (for finite `W`). -/
def Body.read (A : Body W) : Reading W :=
  Classical.epsilon (fun r : Reading W => ∀ s : Reading W, r.hideCost A ≤ s.hideCost A)

/-- Slack factor for packing two body chains of total length `n`. -/
def packConst (n : ℕ) : ℝ := (100 * (n + 2 : ℝ)) ^ 12

/-- Interface for the two-chain page theorem. A single page may be chosen with digit
sets assigned to bodies monotonically; hiding those digits gives a reading hiding
the corresponding body with controlled cost, for all bodies in either of two prescribed
chains. Moreover in the first chain actual subgroups get exact coset readings. -/
def TwoChainPages : Prop :=
  ∀ {W : Type} [AddCommGroup W] [Finite W] {S T : Set (Body W)},
    IsChain (· ≤ ·) S → IsChain (· ≤ ·) T →
    ∀ {D : ℝ}, digitLoss W ≤ D → (∀ A ∈ S ∪ T, A.err ≤ D) →
    ∃ (ι : Type) (_ : Fintype ι) (p : Page W ι) (hid : Body W → Set ι),
      Monotone hid ∧ hid 0 = ∅ ∧ hid ⊤ = Set.univ ∧
      (∀ A ∈ S ∪ T,
        (p.read (hid A)ᶜ).hideCost A ≤ packConst (S.ncard + T.ncard) * D) ∧
      (∀ H, Body.subgroup H ∈ S → p.read (hid (Body.subgroup H))ᶜ = Reading.coset H)

variable {V : Type} [AddCommGroup V]

/-- Log number of different errors in additivity. -/
def quasiLoss (f : W → V) : ℝ :=
  logSize {e | ∃ x y, f (x+y) - f x - f y = e}

end OAI.NumberTheory.Langlands
