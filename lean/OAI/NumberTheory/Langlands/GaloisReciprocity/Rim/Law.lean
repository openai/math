module

public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Age
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.Pay
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Coeff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
public import OAI.NumberTheory.Langlands.Profile.Pull
public import OAI.NumberTheory.Langlands.Profile.Interaction

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# A surface winding bound

Surface version of the cost estimate (P8 §§71–72). On a flat slot,
add an age slope κ to a marker reading (label-dependent, normalized).
This has bounded signed fee for every symmetric clip. "Flat", winding
coefficients and the bound all use one direction, either normal or
checked; notably the reading uses inverse label in those coordinates.
No constraint on which ranking the slot uses.
-/

namespace Rim

open ArithmeticGeometry.Langlands

open Filter ArithmeticIntersections Lab EN

variable {K : Sky} {H : GField} {S : Static} {X : Shape K} {L : ℝ}

/-- Slot profile seen from the chosen side. -/
def sight (s : Side) (f : Profile K.G) : Profile K.G :=
  match s with
  | .low => f
  | .high => f.adjoint

/-- Label at a location as seen from the chosen side. -/
def label (s : Side) (π : K.G →ₜ* H.G) (z : K.Z) : H.G :=
  match s with
  | .low => π z.2
  | .high => (π z.2)⁻¹

/-- Flat band supported over a set of labels `C`. -/
def Flat (X : Shape K) (s : Side) (π : K.G →ₜ* H.G) (C : Set H.G) (I : FBand L) (a : ℝ) :
    Prop :=
  (sight s X.thick : K.Z → ℝ) =ᵐ[K.κ] ((Profile.colored I.lo I.hi C a).pull π : K.Z → ℝ)

/-- `x` displays static markers on labels: on masks confined to label
`β`, it agrees with marker `M β`. -/
def Displays (F : Surface K S) (s : Side) (π : K.G →ₜ* H.G) (C : Set H.G)
    {A} (M : H.G → S.Flag A) (x : (F.slot X).Flag A) : Prop :=
  ∀ β ∈ C, ∀ {Y : Shape K} (m : Y.Mask X),
    (∀ᵐ z ∂K.κ, Y.thick z ≠ 0 → label s π z = β) →
      (F.res m).flag x = (F.slot Y).play (M β)

/-- Unit-rank budget from the arithmetic winding theorem; `q` is
the log-alphabet ratio. -/
def budget (I : FBand L) (a κ q c : ℝ) : ℝ :=
  c * I.lower * a^2 * I.len * ((1+κ) * Real.log (2 / I.len) + q / κ)

/-- Static markers. Normalize to standard deviation one when reading
to a nontrivial alphabet. -/
structure Mic (S : Static) where
  mark {A B : Alphabet} : Piece A B → S.Flag A

/-- Signed fee conclusion for a surface, projection and coefficient. -/
structure Law (F : Surface K S) (N : Mic S)
    {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : ZpMatRep p (AbsGal ℚ) ι) (G : GField) (π : K.G →ₜ* H.G) (c : ℝ) : Prop where
  bound (s : Side) {X : Shape K} (hX : X.Regular)
    {C : Set H.G} (hC : Winding.Coset G H C)
    {L} (I : FBand L) (hI : I.len ≤ 0.54)
    {a : ℝ} (ha : 0 < a) (hflat : Flat X s π C I a)
    (m : ℕ) (hm : 0 < m)
    (D E : ALab finiteKit) (r : H.G → Piece D.lab E.lab)
    (hD : ∀ x : D, p^m • x = 0)
    (hE : ∀ x : E, p^m • x = 0) (hc : 1 < Nat.card E)
    (hr : Winding.IsReading ρ m H C D E r)
    {x : (F.slot X).Flag D.lab} (hx : Displays F s π C (fun β => N.mark (r β)) x)
    {κ T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) :
      (F.fee X).pay (((F.age X).scale κ + x) ⊓ Score2.constant T ⊔ Score2.constant (-T)) ≤
        ↑(budget I a κ (Real.log (Nat.card D) / Real.log (Nat.card E)) c)

end Rim
end OAI.NumberTheory.Langlands.GaloisReciprocity
