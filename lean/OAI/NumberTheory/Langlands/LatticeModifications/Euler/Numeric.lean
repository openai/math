module

public import OAI.NumberTheory.Langlands.LatticeModifications.Euler
public import OAI.NumberTheory.Langlands.LatticeModifications.DirSpace
public import OAI.NumberTheory.Langlands.LatticeModifications.Vol.Formula
public import OAI.NumberTheory.Langlands.AG.DimensionDefs

/-!
# Volume over arbitrary proper cycles

The cycle is given component-wise, as a finite sum with real coefficients
of proper schemes of dimension ≤ d mapping in (e.g. inclusions into the
support). As in the text we integrate component-wise, using the actual product
of projective bundles over each piece. Numerical intersections use Euler
finite differences. The divisor class H has a representative in the augmentation
ideal (e.g. any real linear combination of c(L)); as in the text one uses the
negative of the sub-line *class*, i.e. we pass c(O(1)).
-/

@[expose] public section
noncomputable section
open CategoryTheory Finset
namespace OAI.NumberTheory.Langlands.LatticeModifications.Euler
open AG Space Vol

variable {k : Type} [Field k] {X Y : Space k}

structure ProperDim (X : Space k) (d : ℕ) : Prop where
  proper : Proper (toPt X)
  dim_le : AG.dim X ≤ d

structure Piece (X : Space k) (d : ℕ) where
  Y : Space k
  good : ProperDim Y d
  f : Y ⟶ X
  mult : ℝ

abbrev Cycle (X : Space k) (d : ℕ) := List (Piece X d)

variable {d : ℕ} {ι : Type}

/-- Integration over components, for classes of filtration ≥ d. -/
def integral (C : Cycle X d) : R X →ₗ[ℝ] ℝ :=
  (C.map (fun p => p.mult •
    (deg p.Y).comp (bc p.f).toLinearMap)).sum

/-- Integration over direction spaces over components, for classes of
filtration at least the direction dimension. -/
def dirIntegral (E : ι → QC X) (C : Cycle X d) : R (DirSpace E) →ₗ[ℝ] ℝ :=
  (C.map (fun p => p.mult •
    (deg _).comp (bc (DirSpace.pullback E p.f)).toLinearMap)).sum

variable (E : ι → QC X)

def hyper (i : ι) : R (DirSpace E) := c (DirSpace.O1 E i).cls

variable [Fintype ι] (C : Cycle X d) (n : ι → ℕ) (H : R X)

/-- Top Segre degree, including factorial. -/
def mixed (t : ℕ) (a : ι → ℕ) : ℝ :=
  dirIntegral E C
    (dp t (bc (DirSpace.π E) H) * ∏ i, hyper E i ^ (n i - 1 + a i))

/-- vol:integral. -/
def volume (w : ι → ℝ) (j : ℝ) : ℝ :=
  contact (dirDim n d) (dirIntegral E C) (bc (DirSpace.π E) H) (hyper E) w j

/-- vol:formula (target for any H in the augmentation ideal, positive
ranks n i, and positive weights w). -/
structure Formula [DecidableEq ι] (w : ι → ℝ) : Prop where
  expansion_eq (j : ℝ) (hj : 0 ≤ j) :
    volume E C n H w j = expansion n d w (mixed E C n H) j
  leading : ∃ P : Polynomial ℝ, ∀ j, 0 ≤ j →
    volume E C n H w j =
      dp (∑ i, n i) j * (∏ i, (w i)⁻¹ ^ n i) * integral C (dp d H) +
        j ^ ((∑ i, n i)+1) * P.eval j

/-- Vanishing and normalization at zero Segre index. -/
structure Rule : Prop where
  deficient (t : ℕ) (b : ι → ℕ)
    (ht : t + (∑ i, b i) = dirDim n d) (hb : ∃ i, b i < n i - 1) :
    dirIntegral E C (dp t (bc (DirSpace.π E) H) * ∏ i, hyper E i ^ b i) = 0
  index_zero : mixed E C n H d 0 = integral C (dp d H)

lemma Rule.formula [DecidableEq ι] (r : Rule E C n H) (hn : ∀ i, 0 < n i)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    Formula E C n H w := by
  have e (j : ℝ) (hj : 0 ≤ j) :
      volume E C n H w j = expansion n d w (mixed E C n H) j :=
    contact_eq_expansion _ _ _ _ _ _ r.deficient (fun _ _ _ => rfl) hn hw hj
  obtain ⟨P, hP⟩ := expansion_leading n d w (mixed E C n H)
  exact ⟨e, P, fun j hj => by rw [e j hj, hP, r.index_zero]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Euler

