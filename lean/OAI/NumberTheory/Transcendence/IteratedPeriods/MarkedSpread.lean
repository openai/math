module

public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.RingTheory.Smooth.StandardSmooth

/-!
# Affine spreads with a distinguished complex point

A marked spread is geometrically integral and comes with a submersive
presentation of its coordinate ring. Its inclusion in the complex numbers
gives the distinguished point, and the presentation gives affine coordinates
on the set of complex points.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open MvPolynomial

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

/-- A coordinate model. Inclusion of A in ℂ gives the distinguished point.
`geometric` declares geometric integrality. `P` gives equations, and in
particular smoothness (submersive presentation).
-/
structure MarkedSpread where
  E : IntermediateField ℚ ℂ
  [finiteE : FiniteDimensional ℚ E]
  le : E ≤ qbar
  A : Subalgebra E ℂ
  geometric (F : Type) [Field F] [Algebra E F] : IsDomain (A ⊗[E] F)
  ι : Type
  σ : Type
  [vars : Fintype ι]
  [rels : Fintype σ]
  P : Algebra.SubmersivePresentation E A ι σ

attribute [instance] MarkedSpread.finiteE MarkedSpread.vars MarkedSpread.rels

namespace MarkedSpread

variable (W : MarkedSpread)

instance : Algebra.IsStandardSmooth W.E W.A :=
  W.P.isStandardSmooth

/-- Points of the model over its E. -/
abbrev Pt := W.A →ₐ[W.E] ℂ

def coord (h : W.Pt) : W.ι → ℂ := fun i => h (W.P.val i)

def locus : Set (W.ι → ℂ) := Set.range W.coord

def generic : W.ι → ℂ := W.coord W.A.val

/-- Coefficient extension ℚbar. -/
def qpoly (p : MvPolynomial W.ι W.E) : MvPolynomial W.ι qbar :=
  MvPolynomial.map (IntermediateField.inclusion W.le).toRingHom p

def poly (a : W.A) : MvPolynomial W.ι qbar :=
  W.qpoly (W.P.σ a)

@[simp]
lemma generic_mem : W.generic ∈ W.locus := ⟨_, rfl⟩

lemma aeval_qpoly (x : W.ι → ℂ) (p : MvPolynomial W.ι W.E) :
    aeval x (W.qpoly p) = aeval x p :=
  eval₂_map _ x _ p

lemma aeval_poly (h : W.Pt) (a : W.A) :
    aeval (W.coord h) (W.poly a) = h a := by
  unfold coord
  rw [poly, aeval_qpoly, ← comp_aeval, AlgHom.comp_apply, W.P.aeval_val_σ]

end MarkedSpread

/-- Existence and genericity of marked spreads for finite sets of complex numbers. -/
class MarkedSpreadSupply : Prop where
  connected (W : MarkedSpread) : IsConnected W.locus
  generic_point (W : MarkedSpread) {x : W.ι → ℂ} {p : MvPolynomial W.ι qbar} :
    x ∈ W.locus → aeval W.generic p = 0 → aeval x p = 0
  exists_for {s : Set ℂ} (hs : s.Finite) :
    ∃ W : MarkedSpread, s ⊆ W.A ∧ (W.A : Set ℂ) ⊆ IntermediateField.adjoin ℚ s

end OAI.NumberTheory.Transcendence.IteratedPeriods
