module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagStates
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Separating orientations at a Hodge grid

 Following Estimates G10 and §9. See especially
`FlagInterpolation.SeparatedOrientations`, for G.13 and consequential rules.
Here tape calculations take place over complex germs on an ultrafilter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

section

variable {Ω : Type} {u : Ultrafilter Ω}
variable {I : Type}

/-- Tempered change of frame (for coordinates already moving, when applicable). -/
structure Clear (K : LogScale u) [Fintype I] [DecidableEq I]
    (g : Matrix I I (UltraGerm u ℂ)) : Prop where
  unit : IsUnit g
  small : K.log.All .sub g
  rev : K.log.All .sub g⁻¹

/-- Conjugate flags in integral coordinates. -/
def Reflect (F G : Tape (UltraGerm u ℂ) I) : Prop :=
  ∀ p v, v ∈ F p ↔ (germMap u (starRingEnd ℂ)) ∘ v ∈ G p

variable [Digit] [Arena.Facts] {B : Batch Ω} {t : Therm}

/-- Join embeds a product of intervals, also adding lengths and squared distances. -/
structure IntervalComplements [Finite I] (p b i j : FullBand B t I) : Prop where
  low : i ⊓ j = p
  high : i ⊔ j = b
  left ⦃x y⦄ (hx : x ∈ Set.Icc p i) (hy : y ∈ Set.Icc p j) : (x ⊔ y) ⊓ i = x
  right ⦃x y⦄ (hx : x ∈ Set.Icc p i) (hy : y ∈ Set.Icc p j) : (x ⊔ y) ⊓ j = y
  length ⦃x y⦄ (hx : x ∈ Set.Icc p i) (hy : y ∈ Set.Icc p j) :
    (x ⊔ y).length = x.length + y.length - p.length
  inf ⦃x y x' y'⦄ (hx : x ∈ Set.Icc p i) (hy : y ∈ Set.Icc p j)
    (hx' : x' ∈ Set.Icc p i) (hy' : y' ∈ Set.Icc p j) :
    (x ⊔ y) ⊓ (x' ⊔ y') = x ⊓ x' ⊔ y ⊓ y'
  sq ⦃x y x' y'⦄ (hx : x ∈ Set.Icc p i) (hy : y ∈ Set.Icc p j)
    (hx' : x' ∈ Set.Icc p i) (hy' : y' ∈ Set.Icc p j) :
    (x ⊔ y).sq (x' ⊔ y') = x.sq x' + y.sq y'

namespace Station

variable (S : Station B t)

structure Ready (P : PairGauge) (σ : ℕ → ℝ) : Prop extends Grid.Core P S.K S.N σ S.W where
  trace : B.Trace S.K

structure Pitched (P : PairGauge) (σ : ℕ → ℝ) : Prop extends S.Ready P σ where
  built : Grid.Built P S.K S.N σ S.W

variable (I : Type) [Fintype I] [DecidableEq I]

/-- An assignment. -/
structure AdaptedOrientations where
  frame : Ω → Matrix I I ℂ
  deg : Side → I → ℤ
  clear : Clear S.K (matrixGerm B.U frame)
  range (s : Side) : InScale S.N (deg s)

namespace AdaptedOrientations

variable {S I} (X : S.AdaptedOrientations I)

/-- Value of the assignment. -/
def total : ComplexBand B t I :=
  tableau S.W (X.deg .plus) (X.deg .minus) X.frame

/-- Value of the assignment after replacing degrees in the opposite
orientation by -N. -/
def part (s : Side) : ComplexBand B t I :=
  (S.rim s (X.deg s)).wire X.frame

/-- Tape of one orientation. -/
def flag (s : Side) : Tape (UltraGerm B.U ℂ) I :=
  push (matrixGerm B.U X.frame) (std (X.deg s))

def shear (i j : I) (z : Ω → ℂ) (ω : Ω) : Matrix I I ℂ :=
  X.frame ω * transvection i j (z ω) * (X.frame ω)⁻¹

end AdaptedOrientations

/-- G.13 and oriented readings. -/
structure Facets : Prop where
  shard : IntervalComplements (S.bottom I) (S.top I) (S.pole I .plus) (S.pole I .minus)
  fixed {g : Ω → Matrix I I ℂ} (hg : Clear S.K (matrixGerm B.U g))
    {p} (hp : Grid.In S.N p) : (S.const I p).wire g = S.const I p
  axis (s) {F : Tape _ I} (hf : Fits S.N F) :
    S.Inside (S.face s F) ∧ S.face s F ≤ S.pole I s
  recipe (s) {F : Tape _ I} (hf : Fits S.N F) {x} :
    S.IsFace s F x ↔ S.face s F = x
  equivariant (s) {F : Tape _ I} (hf : Fits S.N F) {g : Ω → Matrix I I ℂ}
    (hg : Clear S.K (matrixGerm B.U g)) :
    S.face s (push (matrixGerm B.U g) F) = (S.face s F).wire g
  reflect (s) {F G : Tape _ I} (hf : Fits S.N F) (hg : Fits S.N G) (r : Reflect F G) :
    (S.face s F).conj = S.face s.opp G
  meet_join (s) {F G : Tape _ I} (hf : Fits S.N F) (hg : Fits S.N G)
    {A} (hc : Clear S.K A) {d e} (ha : Shows F d A) (hb : Shows G e A) :
    S.face s (F ⊓ G) = S.face s F ⊓ S.face s G ∧
    S.face s (F ⊔ G) = S.face s F ⊔ S.face s G
  localizing : (S.bottom I).Saturated (S.top I)
  interval (X : S.AdaptedOrientations I) : S.Inside X.total ∧ (S.bottom I).Saturated X.total
  one_side (X : S.AdaptedOrientations I) (s) : X.part s = S.face s (X.flag s)
  both (X : S.AdaptedOrientations I) : X.total = X.part .plus ⊔ X.part .minus
  dist (X Y : S.AdaptedOrientations I) :
    X.total.sq Y.total =
      (X.part .plus).sq (Y.part .plus) + (X.part .minus).sq (Y.part .minus)
  twice (X : S.AdaptedOrientations I) (r : Reflect (X.flag .plus) (X.flag .minus))
    {g : Ω → Matrix I I ℂ} (hg : Clear S.K (matrixGerm B.U g))
    (hre : (matrixGerm B.U g).map (germMap B.U (starRingEnd ℂ)) = matrixGerm B.U g) :
    X.total.sq (X.total.wire g) = 2 * (X.part .plus).sq ((X.part .plus).wire g)
  shear (X : S.AdaptedOrientations I) (s) {i j : I} (ne : i ≠ j) (le : X.deg s i ≤ X.deg s j)
    {z : Ω → ℂ} (hz : ∀ᶠ ω in B.U, ‖z ω‖ = 1) :
    (X.part s).sq ((X.part s).wire (X.shear i j z)) =
      algebraMap ℝ _ (2 * (X.deg s j - (X.deg s i : ℝ)) * t.width ^ 2)

end Station

end

def SeparatedOrientations : Prop :=
  ∃ _ : Arena.Facts, ∀ [Digit] {Ω} {B : Batch Ω} [B.VanishingBatch] {t}
    {S : Station B t} {P σ}, S.Ready P σ →
      ∀ (I : Type) [Fintype I] [DecidableEq I], S.Facets I

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
