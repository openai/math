module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo.ProductForms

/-!
# Opposite Gaussian choice

On the *same real* sheaf, define scalar multiplication by z as the
existing one by its complex conjugate. This corresponds to the opposite
Gaussian choice: i then acts by negative i, hence on representatives
by the negative Gaussian rotation
(`HarmonicData.Good.rotate`, linearity and construction of `Expr.i`
from `Symbol.i`). We don't reclaim or reconstruct any sheaf for this
choice; this is just a statement about the two square roots of -1.

Here also is a conjugate linear identification of the same harmonic
space (so complex linear for this other choice).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo
open scoped CompactlySupported
attribute [local instance low] InnerProductSpace.complexToReal
open CategoryTheory Sites Forms HeckeLFunctions HeckeLFunctions.Lift Filter Topology

variable {k : Type} [Field k] [Points k]
  {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {D : Display k} {S : Deck D G.Z}
  {U : Setup D (Div G)} {H : Harmonic G.K}
  {l : U.Leaf H} {deg : Div G →ₗ[ℝ] ℝ}
  (s : Solo G S l deg)

def opposite : H ≃ₗ⋆[ℂ] Γₘ U.family.O :=
  H.quat.J.toLinearEquiv.trans s.forms

theorem opposite_pull (z v) :
    s.formsAction.pull z (s.opposite v) = s.opposite (H.pull z v) := by
  rw [opposite, LinearEquiv.trans_apply, s.pull_forms, LinearEquiv.trans_apply]
  change s.forms (H.pull z (H.quat.J v)) = s.forms (H.quat.J (H.pull z v))
  simp only [Harmonic.pull, smul_apply, map_smulₛₗ,
    Complex.conj_ofReal, H.commute]

theorem opposite_converges (x y) :
    U.family.Converges (fun i => s.opposite (x i)) (s.opposite y) ↔ Tendsto x atTop (𝓝 y) :=
  (s.converges (fun i => H.quat.J (x i)) (H.quat.J y)).trans
    H.quat.J.isometry.isEmbedding.tendsto_nhds_iff.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo
