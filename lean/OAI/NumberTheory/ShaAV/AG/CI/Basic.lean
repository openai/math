module

public import OAI.NumberTheory.ShaAV.Smooth.Tangent

/-!
# Transversality

We consider intersections cut out by forms of a common degree on a
projective algebraic set. We will not require that the forms are nowhere
identically zero, nor that the number of forms equals the dimension,
unless explicitly indicated. Transversality will mean that at each
intersection point their linear terms cut out just the zero tangent vector.
-/

@[expose] public section

namespace SAV

/-- Common zero locus. -/
def zeros {α ι : Type*} (f : ι → α → ℂ) : Set α :=
  {x | ∀ i, f i x = 0}

theorem mem_zeros {α ι : Type*} {f : ι → α → ℂ} {x : α} :
    x ∈ zeros f ↔ ∀ i, f i x = 0 := Iff.rfl

namespace PV

variable (X : PV) {ι : Type*}

/-- Injectivity of test values on tangent vectors,
in the normalized chart. Used for forms of degree `d`, at common zeros. -/
def TransverseAt (x : X) (d : ℕ) (f : ι → X → ℂ) : Prop :=
  ∀ P : ι → MvPolynomial X.ι ℂ, (∀ i, (P i).IsHomogeneous d) →
    (∀ i, X.ev (P i) = f i) →
    ∀ v ∈ X.tangent x (X.lead x), (∀ i, dPol (P i) (X.coord x) v = 0) → v = 0

/-- Transversality at every common zero. -/
def Transverse (d : ℕ) (f : ι → X → ℂ) : Prop :=
  ∀ x ∈ zeros f, X.TransverseAt x d f

end PV
end SAV
