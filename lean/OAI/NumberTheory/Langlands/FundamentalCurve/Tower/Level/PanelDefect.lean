module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AlignUnary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.RealizeTip
import OAI.NumberTheory.Langlands.ED.Scalar.Ambient

/-! Row defect on slot panels -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith ED Renewal Filter _root_.Topology
open scoped InnerProductSpace

variable [Division] [Division.Laws] [PencilExtension.{0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
  {d : Type} [Fintype d]

theorem defect_tip
    {F : Parade B.P r q.G d} {u : (d → ℂ) →ₗ[ℂ] (lie q).height}
    (h : Guest l (T.motion q) B.heightScalar F)
    (rr : F.Realizes l (T.motion q) B.heightScalar (close := true) u)
    {g} (tip : l.Tip g 1)
    (w : ℕ → ℝ) (x : d → GaussRat) :
    Tendsto (fun n => (lie q).rowDefect
      (panel F (T.motion q) false (w n) (g n))
      x (u (GaussRat.toComplex ∘ x))) atTop (𝓝 0) := by
  let y := GaussRat.toComplex ∘ x
  let v := u y
  let A (n : ℕ) : Diagram d (lie q).H.B := panel F (T.motion q) false (w n) (g n)
  have gram_lim : Tendsto (fun n => gram (A n) y y) atTop (𝓝 ⟪v, v⟫_ℂ) := by
    have j := tip.moment_div.ofReal.const_mul ⟪v, v⟫_ℂ

    rw [TimeGroup.scale_one, Complex.ofReal_one, mul_one] at j
    refine j.congr fun n => ?_
    exact ((h.gram_eq false (w n) (tip.ok n) (tip.pos n) y y).trans
      ((h.facts.slot_gram_score rr.shift_eq (w n) (tip.ok n) (tip.pos n) y y).trans
        (by rw [mul_div_assoc,Complex.ofReal_div]))).symm
  have vec_lim : Tendsto
      (fun n => B.heightScalar.vec ((lie q).realDiagram (A n)) y)
      atTop (𝓝 v.val) := by
    refine (slot_limit rr tip w y).congr fun n => ?_
    exact (h.mark_eq false (w n) (tip.ok n) (tip.pos n) y).symm.trans
      ((T.motion q).D.sub.coe_hvec _ _ (h.horizontal false (w n) (tip.ok n) (tip.pos n)) y)
  have coeff := (tendsto_const_nhds (x := v.val)).inner (𝕜 := ℂ) vec_lim
  have left := Complex.continuous_re.continuousAt.tendsto.comp gram_lim
  have right := Complex.continuous_re.continuousAt.tendsto.comp coeff
  have b := (left.add_const (‖v‖ ^ 2)).sub (right.const_mul (2 : ℝ))
  have e : (⟪v, v⟫_ℂ).re + ‖v‖ ^ 2 - 2 * (⟪v.val, v.val⟫_ℂ).re = 0 := by
    change RCLike.re ⟪v, v⟫_ℂ + ‖v‖ ^ 2 - 2 * RCLike.re ⟪v, v⟫_ℂ = 0
    rw [inner_self_eq_norm_sq]
    ring
  rw [e] at b
  exact b

theorem spect_defect (h : Ballroom (T.motion q) B.heightScalar false)
    {D : Diagram d (lie q).H.B} (hD : (lie q).hScalar.Horizontal D)
    {Z : (lie q).H.B} (pos : 0 < brank Z) (x : d → GaussRat) (v : (lie q).height) :
    let E := D.post (tRight Z)
    (lie q).hScalar.Horizontal E ∧
      (lie q).rowDefect E x v = (lie q).rowDefect D x v := by
  intro E
  have : (lie q).H.Coherent := h.compatible.toCoherent
  let L := lie q
  have hE : L.hScalar.Horizontal E := hD.spect h.scalar pos
  let y := GaussRat.toComplex ∘ x
  have marked := h.mark_eq hE hD (hD.vec_spect h.scalar pos y)
  have eq : B.heightScalar.vec (L.realDiagram E) y = B.heightScalar.vec (L.realDiagram D) y :=
    ((T.motion q).D.sub.coe_hvec _ _ hE y).symm.trans
      ((congrArg Subtype.val marked).trans ((T.motion q).D.sub.coe_hvec _ _ hD y))
  refine ⟨hE, ?_⟩
  unfold rowDefect
  dsimp only
  have g : gram E y y = gram D y y := hD.gram_spect h.scalar pos y y
  rw [g, eq]

