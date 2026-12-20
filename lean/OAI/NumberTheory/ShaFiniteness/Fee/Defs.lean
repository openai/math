module
public import OAI.NumberTheory.ShaFiniteness.Op.Script
public import OAI.NumberTheory.ShaFiniteness.Flags.Gate
public import OAI.NumberTheory.ShaFiniteness.FS.Menu

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits NSA
open OAI.NumberTheory.RankCircuits.Square (Stamp)

namespace Fee

variable (D : Script)

abbrev BranchMat := Gal(D.K/ℚ) → Op D.S D.K Gate

def OkMat (A : BranchMat D) : Prop := ∀ g, (A g).Good D.n ∧ (A g).Pure

/-- Partition into `N` blocks with a suffix prescription on each.
`none` leaves the whole block; `some t` uses kernel of restriction
to thinner slot `t`. Move this cut by `A`. Shrink the lattice used
in computing this cut's degree by extra conditions `extra`. -/
structure Probe where
  N : ℕ
  block : D.S ⟶ᵢ fixed (Fin N)
  thinner : Fin N → Option Stamp
  A : BranchMat D
  B : BranchMat D
  extra : Finset (BranchMat D)
  okA : OkMat D A
  okB : OkMat D B
  okExtra : ∀ x ∈ extra, OkMat D x
  inv₁ : B * A = 1
  inv₂ : A * B = 1

end Fee

structure Fee (D : Script) where
  slot : Stamp
  probe : Option (Fee.Probe D)

namespace Fee

variable {D : Script}

def ordinary (s : Stamp) : Fee D := ⟨s, none⟩

structure Valid (M : Menu) (f : Fee D) : Prop where
  mem : f.slot ∈ M
  thinner {p} : f.probe = some p → ∀ i t, p.thinner i = some t → t ∈ M ∧ t.Thin f.slot

variable {M M' : Menu} {f : Fee D} {s : Stamp}

theorem valid_ordinary (hs : s ∈ M) : (ordinary s : Fee D).Valid M where
  mem := hs
  thinner h := by cases h

theorem Valid.mono (h : f.Valid M) (hm : M ≤ M') : f.Valid M' where
  mem := hm h.mem
  thinner e i t he := ⟨hm (h.thinner e i t he).1, (h.thinner e i t he).2⟩

end Fee
end OAI.NumberTheory.ShaFiniteness
