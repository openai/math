module

public import OAI.NumberTheory.Langlands.Harmonic.HarmonicPull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.DivPull
public import OAI.Analysis.Langlands.PSquare.SquareHilbert
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.DeckSections

/-! Domain of the unary connecting product and its two actions. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product

open Analysis.Langlands
open scoped CompactlySupported
attribute [local instance low] InnerProductSpace.complexToReal
open TimeGroup Sites

variable (G : Ground) (H : Harmonic G.K)

/-- Real divisors. -/
abbrev Div := C_c(G.Pt, ℝ)

/-- The tensor-profile pairs. -/
abbrev Pairs := PSquare ℝ H × Div G

/-- Weight for twisting equivariant extensions by ⟨−1⟩. -/
def weight : G.Z →* ℝ where
  toFun z := (scale z)⁻¹
  map_one' := by simp
  map_mul' _ _ := by rw [scale_mul, mul_inv]

/-- Weight for twisting harmonic forms by ⟨−1/2⟩. -/
def half : G.Z →* ℝ where
  toFun z := (Real.exp (z.1.toAdd / 2))⁻¹
  map_one' := by simp
  map_mul' _ _ := by simp [add_div, Real.exp_add, mul_comm]

lemma half_sq (z : G.Z) : (half G z)^2 = weight G z := by
  simp only [half, weight, MonoidHom.coe_mk, OneHom.coe_mk, scale, pow_two,
    ← mul_inv, ← Real.exp_add, add_halves]

/-- Normalized action U_z on the real Hilbert space. -/
def unitPull (z : G.Z) : H →L[ℝ] H := (H.ρ z⁻¹).restrictScalars ℝ

lemma half_pull (z x) : half G z • H.pull z x = unitPull G H z x := by
  rw [H.pull_apply]
  exact inv_smul_smul₀ (Real.exp_ne_zero _) _

variable [ContinuousConstSMul G.Z G.Pt]

/-- Normalized action on profiles. -/
def translate (z : G.Z) : Div G →ₗ[ℝ] Div G := weight G z • G.turn z

lemma translate_apply (z p χ) : translate G z p χ = p (z • χ) := by
  change (scale z)⁻¹ * G.turn z p χ = _
  rw [G.turn_apply, inv_mul_cancel_left₀ (scale_ne_zero _)]

/-- Pullback action. -/
def pull (z : G.Z) : Pairs G H →ₗ[ℝ] Pairs G H :=
  (PSquare.map ((H.pull z).restrictScalars ℝ)).toLinearMap.prodMap (G.turn z)

/-- Normalized pullback action. -/
def normalized (z : G.Z) : Pairs G H →ₗ[ℝ] Pairs G H :=
  (PSquare.map (unitPull G H z)).toLinearMap.prodMap (translate G z)

lemma normalized_eq (z x) : normalized G H z x = weight G z • pull G H z x := by
  have h : PSquare.map (unitPull G H z) =
      weight G z • PSquare.map ((H.pull z).restrictScalars ℝ) :=
    PSquare.ext_sq fun v => by
      rw [smul_apply, PSquare.map_sq, PSquare.map_sq,
        ← half_pull, PSquare.sq_smul, half_sq]
      rfl
  exact Prod.ext (DFunLike.congr_fun h x.1) rfl

/-- Normalized invariants. -/
def invariants (J : Subgroup G.Z) : Submodule ℝ (Pairs G H) :=
  Deck.fixed (fun z : J => normalized G H z.val)

section
variable (deg : Div G →ₗ[ℝ] ℝ)

/-- Discrepancy functional. -/
def discrepancy : Pairs G H →ₗ[ℝ] ℝ :=
  (PSquare.trace (E := H)).toLinearMap.comp (LinearMap.fst ..) - deg.comp (LinearMap.snd ..)

omit [ContinuousConstSMul G.Z G.Pt] in
lemma discrepancy_apply (x) :
    discrepancy G H deg x = PSquare.trace x.1 - deg x.2 := rfl

/-- Pairing hyperplane. -/
def plane : Submodule ℝ (Pairs G H) := LinearMap.ker (discrepancy G H deg)

omit [ContinuousConstSMul G.Z G.Pt] in
lemma plane_iff {x} : x ∈ plane G H deg ↔ PSquare.trace x.1 = deg x.2 := sub_eq_zero

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Product
