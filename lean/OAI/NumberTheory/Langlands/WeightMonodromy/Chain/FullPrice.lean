module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Template
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Price

/-!
# Full-band chain price

Interface for Paper 7, Theorem K as needed in interpolation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MT Analysis.Langlands.Square

variable {X : ℝ}

namespace Template

variable (t : Template X) (m : ℕ) {A : Type} [CommRing A] [Finite A]

/-- The value of the j-th prefix of the multiplication chain. -/
def chain (x y : Ω → A) : ℕ → Ω → A
  | 0 => x
  | j + 1 => frag (t.strip m (j+1)) (chain x y j * y)

lemma uses_chain {S : Set ℕ} {x y : Ω → A} (hx : Uses S x) (hy : Uses S y) (j : ℕ) :
    Uses S (t.chain m x y j) := by
  induction j with
  | zero => rw [chain]; exact hx
  | succ j ih => rw [chain]; exact (ih.map₂ hy (· * ·)).frag _

end Template

/-- Cost of reading the final output at temperature H after the anchor tap. -/
def outputCost (B : Bank) (t : Template X) (m : ℕ)
    {A : Type} [CommRing A] [Finite A] (x y : Ω → A) (δ a H : ℝ) : ℝ :=
  price δ (fun M : Model B =>
    M.Tap (fun _ => a) x ∧ M.Tap (fun _ => H) (t.chain m x y m))
  - price δ (fun M : Model B => M.Tap (fun _ => a) x)


/-- Full-band price assertion for a bank at p. -/
structure FullPrice (B : Bank) (p : ℕ) : Prop where
  bound {X : ℝ} {t : Template X} (ht : t.Good)
    {m : ℕ} (hm : 1 ≤ m) (hm' : (m : ℝ) ≤ X)
    {δ H h : ℝ} (hH : 0 < H)
    (hδ : X⁻¹ ≤ δ * H) (hδ' : δ * H ≤ 1)
    (hh : 0 ≤ h) (hh' : h ≤ H)
    (F : Type) [Field F] [Finite F] [CharP F p]
    {i j : ℕ} (hne : i ≠ j) :
    ω.real t.home * Real.log (Nat.card F) *
      (H - h + δ * (H - h)^2 - X⁻¹ ^ 100 * H)
    ≤ outputCost B t m (leaf i (t.anchor m) F) (leaf j t.drive F)
       δ (h * weight X m / ratio X) H

end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
