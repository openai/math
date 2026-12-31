module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Pannier
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Stage
import OAI.NumberTheory.Langlands.Finset.Direct
import OAI.Combinatorics.Langlands.GapSup

/-! Rank and stitch estimates on a pannier. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Pannier

open Combinatorics.Langlands Langlands

variable {Y Z : Type*} (b : Pannier Y)

abbrev map (f : Y → Z) : Pannier Z := ⟨b.n, f ∘ b.x⟩

lemma rk_le {C : Ac} [Abel C] [Measured C] {X : C} {f : Y → Sb X} {r : ℝ}
    (h : ∀ j, rk (f (b.x j)) ≤ r) :
    rk (b.join f) ≤ b.n * r := by
  have := Finset.univ.rk_sup_sub_le (f ∘ b.x)
  simp only [Sb.rk_bot, sub_zero] at this
  refine this.trans ((Finset.sum_le_sum (g := fun _ => r) fun j _ => h j).trans ?_)
  simp

lemma sub_le [Lattice Z] [OrderBot Z] [Ranked Z] {f g : Y → Z} {r : ℝ}
    (h : ∀ j, gap (f (b.x j)) (g (b.x j)) ≤ r) :
    rk (b.join f) - rk (b.join g) ≤ b.n * r := by
  calc
    _ ≤ gap (b.join f) (b.join g) := sub_le_sub_left (rk_mono inf_le_right) _
    _ ≤ _ := (gap_sup _ _ _).trans
      ((Finset.sum_le_sum (g := fun _ => r) fun j _ => h j).trans (by simp))

open Langlands.ArithmeticShtukas.Showroom
variable [Wires.ExtensionKit.{0,0}] {I : Type} {U : UFrame I}
  {D B : Cloud} [D.Central] [B.Central]
  {S : Stage D} {R : Stage B} {f : I → TFun D.N B.N}
  (L : Frame S R U f) {d : ℝ} {X}

lemma stitch (q : Y → Raw R f d X) :
    L.stitch (fun i => b.join fun y => q y i) = b.join fun y => L.stitch (q y) := by
  unfold join
  generalize (Finset.univ : Finset (Fin b.n)) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact L.bot _ _
  | insert _ _ _ ih =>
    simp only [Finset.sup_insert]
    rw [← ih, ← L.sup]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Pannier
