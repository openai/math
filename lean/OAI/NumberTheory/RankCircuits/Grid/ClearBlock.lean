module

public import OAI.NumberTheory.RankCircuits.Grid.Clears
public import OAI.NumberTheory.RankCircuits.Pas.Block.Inside

/-!
Clear ratios for block matrices. See Pas.Block.Inside.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA


section

variable {K : Type*} [Field K] [NumberField K]
variable {S I : Type*} [Finite S] [Finite I] {b : K} {r : ℝ}

theorem clear_bundle [Nonempty S] {A : S → Matrix I I K}
    (h : ∀ s, Clear (A s) b r) :
    Clear (Pas.bundle A) b r := by
  have e : b • Pas.bundle A = Pas.bundle (fun s => b • A s) := by
    classical
    ext i j; simp only [Matrix.smul_apply,Pas.bundle_apply]
    split <;> simp
  have g := h (Classical.arbitrary S)
  exact ⟨g.ne,g.whole, e.symm ▸ Pas.integral_bundle (fun s => (h s).integral),
    g.house, e.symm ▸ Pas.rowHt_bundle g.nonneg (fun s => (h s).row)⟩

variable (I)

theorem Clear.strand {A : Matrix S S K} (h : Clear A b r) :
    Clear (Pas.strand I A) b r := by
  have e : b • Pas.strand I A = Pas.strand I (b • A) := by
    classical
    ext i j; simp only [Matrix.smul_apply,Pas.strand_apply]
    split <;> simp
  exact ⟨h.ne,h.whole,e.symm ▸ Pas.integral_strand _ h.integral,h.house,
    e.symm ▸ (Pas.rowHt_strand ..).trans h.row⟩

end

namespace NF

variable {k : NF} {S I : Obj.{0}} [s : HFinite S] [i : HFinite I] {b : k.K} {r : ℝˢ}

theorem clears_bundle [w : Nonempty S] {A : S ⟶ᵢ k.mat I I}
    (h : ∀ a, Clears (A a) b r) :
    Clears (k.bundle A) b r := by standardize with s i w h; exact clear_bundle h

variable (I)

theorem Clears.strand {A : k.mat S S} (h : Clears A b r) :
    Clears (k.strand I A) b r := by standardize with s i h; exact h.strand _

end NF
end OAI.NumberTheory.RankCircuits.Square
