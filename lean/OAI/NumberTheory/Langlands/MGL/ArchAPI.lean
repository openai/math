module

public import OAI.NumberTheory.Langlands.GlobalCharacter
public import OAI.NumberTheory.Langlands.HilbRep.ASmooth
public import OAI.NumberTheory.Langlands.AutDefs
public import OAI.NumberTheory.Langlands.MGL.Decay
public import OAI.NumberTheory.Langlands.MGL.WhittakerCoeff
public import OAI.NumberTheory.Langlands.HeightDefs
public import OAI.NumberTheory.Langlands.MGL.Split

/-!
# Statement of rapid decay of cusp forms

Also the input for applying mirabolic expansion: goodness of Whittaker coefficients.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.MGL

variable {F : Type} [Field F] [NumberField F] {n N : ℕ} {ι : Type}

local notation "G" n:max => MGL n (Adele F)

/-- A smooth family of automorphic forms of moderate growth.

The vectors may come from a representation of a different group, with
equivariance along a homomorphism at infinity. We work on one level at a time.
-/
structure ArchPacket (π : HilbRep (G N)) (m : ℕ) (φ : ArchGL n F →ₜ* ArchGL N F)
    (f : ι → π.ASmooth → G n → ℂ) : Prop where
  add (i v w) : f i (v+w) = f i v + f i w
  smul (i) (c : ℂ) (v) : f i (c • v) = c • f i v
  equiv (i v g h) : f i v (g * ofArch h) = f i (π.aρ (ofArch (φ h)) v) g
  rational (i v γ g) : f i v (rat γ * g) = f i v g
  continuous (i) : Continuous (fun p : π.aLevel m × G n => f i p.1 p.2)
  level : ∃ d, 0 < d ∧ ∀ i, ∀ v ∈ π.aLevel m, ∀ g, ∀ k ∈ levelK n F d,
      f i v (g * k) = f i v g
  growth : ∃ d : ℕ, ∀ S : Set (π.aLevel m), IsCompact S →
      ∃ C, 0 < C ∧ ∀ i, ∀ v ∈ S, ∀ g, ‖f i v g‖ ≤ C * height g ^ d

variable (F)

/-- Interface theorem: Whittaker decay from differentiation, and rapid decay by
mirabolic expansion. -/
class HaveArchDecay : Prop where
  good {n N m : ℕ} (hn : 0 < n) {ι : Type}
    {π : HilbRep (G N)} {φ : ArchGL n F →ₜ* ArchGL N F}
    {f : ι → π.ASmooth → G n → ℂ} (hp : ArchPacket π m φ f)
    {ψ : AddCharacter (Adele F)} (hψ : ψ.IsGlobal) (i : ι)
    {v : π.ASmooth} (hv : v ∈ π.aLevel m) :
    IsGoodWhittaker ψ (whittakerCoeff ψ (f i v))
  rapid {n N m : ℕ} (hn : 0 < n) {ι : Type}
    {π : HilbRep (G N)} {φ : ArchGL n F →ₜ* ArchGL N F}
    {f : ι → π.ASmooth → G n → ℂ} (hp : ArchPacket π m φ f)
    (hu : ∀ i, ∀ v ∈ π.aLevel m, IsCuspidal (f i v))
    (d : ℕ) {S : Set (π.aLevel m)} (hS : IsCompact S) :
    ∃ C, 0 < C ∧ ∀ i, ∀ v ∈ S, ∀ g, detNorm g = 1 →
      ‖f i v g‖ * qheight g ^ d ≤ C

end OAI.NumberTheory.Langlands.MGL
