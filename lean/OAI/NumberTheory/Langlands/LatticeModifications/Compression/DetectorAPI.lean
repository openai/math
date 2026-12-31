module

public import OAI.NumberTheory.Langlands.EN.CoolingDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RayAPI

/-!
# API specification: detector

Paper 4 `comp:probe`. Ordinary isotropic compression on a message.
For fixed dimension bound d and volume ratio bound A, we have a
fixed gap γ>0. There will be a single padded piece providing
the detector (negative temperature direction) for given target lattice,
independent of duration, geometry and digit signal. We state
the estimate in Busemann form at actual states (not tangent). This
suffices e.g. for rays with such presentations at arbitrarily short
durations (tangent pairing by first variation).

The sign convention here: **larger Busemann** at target (i.e., smaller pairing).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {ι B : Type} [Fintype ι] [AddCommGroup B]

/-- A period within the detector's width (R/8), missing all competitor
lattice points at scale 100σ; and a volume bound. -/
structure Separated (J₀ J' : ML ι B) (A R σ : ℝ) : Prop where
  period : ∃ x ∈ J₀, ‖x.1‖ ≤ R/8 ∧ ∀ y ∈ J', 100 * σ ≤ ‖x.1 - y.1‖
  vol : J₀.vol ≤ A * J'.vol

variable {M : Lab finiteKit} {D : ALab finiteKit}

/-- One detector works, with target error β. -/
def Detected (A γ β C : ℝ) (m : Msg ι B M) (J : Mark ι B D)
    (σ R ε : ℝ) : Prop :=
  ∃ (P Q : Lab finiteKit) (q : Piece (M.prod P) Q),
  Real.log (Nat.card Q) ≤ volumeTerm m J.J0 + C ∧
  ∀ {H w}, Good H w → ∀ T,
  let h := (coolDir H q).busemann 0
  (∀ x, Caps D x 0 T →
    calLen w m J T x - β * T * w ≤ h (compress m J T x ⊗ₑ 0)) ∧
  ∀ {D' : ALab finiteKit} {J' : Mark ι B D'}, PatchMark m.σ J' R ε →
  ∀ x, Caps D' x 0 T →
    h (compress m J' T x ⊗ₑ 0) ≤ calLen w m J' T x + β * T * w ∧
    (Separated J.J0 J'.J A R σ →
      h (compress m J' T x ⊗ₑ 0) ≤ calLen w m J' T x - γ * T * w)

def DetectorLaws (d : ℕ) (A γ β C : ℝ) (K : ℕ) : Prop :=
  ∀ {ι B : Type} [Fintype ι] [AddCommGroup B] [Subsingleton B]
    {M : Lab finiteKit} {D : ALab finiteKit}
    {m : Msg ι B M} {J : Mark ι B D}
    {σ R S L ε : ℝ},
    Nat.card ι ≤ d →
    Accuracy K L ε → S ≤ L →
    Patch m J R S ε →
    m.smooth = none → (m.σ = fun _ => σ) →
    0 < σ → σ ≤ ε * R →
    Detected A γ β C m J σ R ε

class DetectorAPI : Prop where
  detector (d : ℕ) (A : ℝ) :
    ∃ γ > 0, ∀ β > 0, ∃ C K, DetectorLaws d A γ β C K

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
