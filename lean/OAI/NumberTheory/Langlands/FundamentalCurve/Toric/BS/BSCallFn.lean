module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS

/-!
# Orders, calls and heat
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

namespace BS

variable (F G : BS A)

instance : Max (BS A) := ⟨fun F G => ⟨_, F.bd.sup G.bd⟩⟩
lemma sup_s (F G : BS A) : (F ⊔ G).s = F.s ⊔ G.s := rfl
instance : Min (BS A) := ⟨fun F G => ⟨_, F.bd.inf G.bd⟩⟩
lemma inf_s : (F ⊓ G).s = F.s ⊓ G.s := rfl

instance : PartialOrder (BS A) := PartialOrder.lift s (fun _ _ => ext)
instance : Lattice (BS A) :=
  Function.Injective.lattice s (fun _ _ => ext) (by intros; rfl) (by intros; rfl)
    sup_s inf_s

lemma le_def : F ≤ G ↔ F.s ≤ G.s := Iff.rfl

/-- Finite nonempty join. -/
def roof {ι : Type*} [Fintype ι] [Nonempty ι] (X : ι → BS A) :=
  Finset.univ.sup' Finset.univ_nonempty X

/-- Call in the displacement from F to G. -/
def call (t : ℝ) : ℝ :=
  (F.addConst t ⊔ G).mean - (F.addConst t).mean

/-- Exponential moment of displacement. -/
def heat (r : ℝ) : ℝ :=
  ∫ p, Real.exp (r * (p.2 - p.1)) ∂(F.s.npairLaw G.s)


variable {ι : Type*} [Fintype ι] [Nonempty ι]

lemma roof_le {X : ι → BS A} {F} : roof X ≤ F ↔ ∀ i, X i ≤ F := by simp [roof]
lemma le_roof (X : ι → BS A) (i : ι) : X i ≤ roof X := roof_le.mp le_rfl i

lemma roof_mono {X Y : ι → BS A} (h : ∀ i, X i ≤ Y i) : roof X ≤ roof Y :=
  roof_le.mpr fun i => (h i).trans (le_roof Y i)

lemma roof_const : roof (fun _ : ι => F) = F :=
  le_antisymm (roof_le.mpr (fun _ => le_rfl)) (le_roof (fun _ => F) (Classical.arbitrary ι))

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
