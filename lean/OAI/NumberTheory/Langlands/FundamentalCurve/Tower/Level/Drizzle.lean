module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Timbre
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Rebate

/-!
# Paying mixed charges by completion of the square
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open ArithmeticIntersections ED HeckeLFunctions Align
open scoped InnerProductSpace PTensor
open Filter

variable [Division] [HaveHeightSpectrum]
variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
open Schatten
attribute [local instance low] InnerProductSpace.complexToReal

variable {d e ι : Type} [Fintype d] [Fintype e] [Fintype ι]
variable {F : Parade B.P r q.G d} {N : Diagram e B.R.B}
variable {x : ι → d → GaussRat} {y : ι → e → GaussRat}
variable {u v : ι → (lie q).harmonic} {w : ℝ} {f g : Profile q.G}

/-- Slot formula under realization. Includes the case of zero mass. -/
@[expose] public def Hears (l : t.Label q.G)
    (F : Parade B.P r q.G d) (x : ι → d → GaussRat) (u : ι → (lie q).harmonic) : Prop :=
  ∀ w f, l.Badge f → ∀ i,
    brank (F.slot w f 0) • B.heightScalar.vec (F.slot w f) (nc (x i)) =
      (f.mean (lie q).heightRep (u i)).val

@[expose] public def Hits (N : Diagram e B.R.B)
    (y : ι → e → GaussRat) (v : ι → (lie q).harmonic) : Prop :=
  ∀ i, B.heightScalar.vec N (nc (y i)) = (v i).val

private lemma crossHeard (a : Hears l F x u) (b : Hits N y v)
    {M} (h : (lie q).Timbre f M) (hf : l.Badge f) :
    B.heightScalar.stripCross (F.slot w f) N x y =
      ⟪M, glis (lie q).harmonic.quat (spread u v)⟫_ℝ := by
  rw [Scalar.stripCross, inner_glis_spread _ h.commutes, mul_assoc, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  change _ * ⟪_, B.heightScalar.vec N _⟫_ℝ = _
  rw [← real_inner_smul_left, a _ _ hf, b, h]
  rfl

omit [Division] [HaveHeightSpectrum] in
private lemma square {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M R t y : E) (d D c : ℝ) (hd : dist t y ≤ d)
    (h : (2:ℝ)⁻¹ • R = -y) (h' : ‖M+R‖^2 = 4*c) :
    c + (⟪M,t⟫_ℝ + ⟪R,t⟫_ℝ) + D ≤
      ‖M‖^2/2 + (2*d^2 + (D - ‖t‖^2)) := by
  have e : c + (⟪M,t⟫_ℝ + ⟪R,t⟫_ℝ) + ‖t‖^2 =
      ‖(2:ℝ)⁻¹ • (M+R) + t‖^2 := by
    rw [norm_add_sq_real, real_inner_smul_left, inner_add_left, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow, h']
    ring
  rw [smul_add, h, add_assoc _ (-y), neg_add_eq_sub] at e
  have g := norm_add_le ((2:ℝ)⁻¹ • M) (t-y)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at g
  rw [dist_eq_norm] at hd
  linarith only [e, sq_nonneg (‖M‖/2 - d),
    pow_le_pow_left₀ (norm_nonneg _) (g.trans (add_le_add le_rfl hd)) 2]

@[expose] public def residue (F : Parade B.P r q.G d) (w : ℝ) (N : Diagram e B.R.B)
    (x : ι → d → GaussRat) (y : ι → e → GaussRat) (u v : ι → (lie q).harmonic)
    (τ : (lie q).Loom) : ℝ :=
  2 * dist (spread u v) τ ^ 2 +
    (B.heightScalar.stripDrop (F.T w) N (F.domain w) x y -
      ‖glis (lie q).harmonic.quat (spread u v)‖^2)

variable [HaveMotionSpectrum] [ModesTheory.{0}] [SetupPricesAPI]
variable (s : l.RunSetup (T.motion q)) {τ : (lie q).Loom}
include s

public lemma rain_le (a : Hears l F x u) (b : Hits N y v)
    (hf : l.Badge f) (hg : l.Badge g) (e : f ⊓ g = 0) (p : (lie q).Pays τ g) :
    F.rain l B.heightScalar w N x y f g ≤
      2 * l.slotCost f + residue F w N x y u v τ := by
  obtain ⟨M,hM⟩ := has_timbre s hf.reg
  obtain ⟨R,hR⟩ := has_timbre s hg.reg
  have eq : 2 * l.slotCost f = ‖M‖^2/2 := by rw [hM.cost s hf.reg]; ring
  rw [Parade.rain,crossHeard a b hM hf,crossHeard a b hR hg,eq]
  exact square M R _ _ _ _ _ (dist_glis_le ..) (hR.half p)
    ((hM.add hR).cost s (l.together s hf.reg hg.reg e))

public lemma rain_right_le (a : Hears l F x u) (b : Hits N y v)
    (hf : l.Badge f) (hg : l.Badge g) (z : TimeGroup q.G) (hz : l.Badge (f.right z))
    (e : f.right z ⊓ g = 0) (p : (lie q).Pays τ g)
    {δ : ℝ} (hc : 2 * l.slotCost f ≤ δ * f.mass)
    (hr : residue F w N x y u v τ ≤ δ * f.mass) :
    F.rain l B.heightScalar w N x y (f.right z) g ≤ δ * (z.scale + 1) * f.mass := by
  apply (rain_le s a b hz hg e p).trans
  rw [slotCost_right s z hf.reg hz.reg]
  linarith only [hr, mul_le_mul_of_nonneg_left hc z.scale_pos.le]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
