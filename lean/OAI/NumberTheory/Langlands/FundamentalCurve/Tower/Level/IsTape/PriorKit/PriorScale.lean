module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.PriorKit.PriorFinish
import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.RelayRule
import OAI.NumberTheory.Langlands.FundamentalCurve.FocusPath
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.FocusArrow
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TapeRotate

/-! Scaling by tensoring on the left. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.PriorKit
open Slot
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} {hl : L.IsTape l} (k : PriorKit hl)
    {X Y : B.R.N} {w u : NNReal}
variable {q p : Nat.Primes} {f g : Profile L.K}


@[instance_reducible] private def scale (X : B.R.N) : PriorKit hl where
  E := X ⊗ₒ k.E
  Z := X ⊗ₒ k.Z
  α := X ◁ₐ k.α
  β := X ◁ₐ k.β
  P := L.unary.ten.lcyl X k.P
  Q := L.unary.ten.lcyl X k.Q
  K := L.unary.ten.lcyl X k.K
  compl := lcyl_compl _ k.compl _
  split := k.split.lcyl _ _
  inv a := by
    rw [WireSys.Emb.app_lcyl, WireSys.Emb.app_lcyl, (k.inv a).1, (k.inv a).2]
    exact ⟨rfl,rfl⟩

public lemma rect_iff :
    L.unary.ten.rect (hl.kernel w f) k.P ≤ hl.backside w g k.K ↔
      L.unary.ten.rect k.P (hl.kernel w f) ≤ hl.jet w g k.K := by
  rw [backside, ← L.unary.ten.braid_rect k.P, L.unary.map_hom_le_iff]

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

private lemma scale_fits (X : B.R.N) (h : k.Fits f g) : (k.scale X).Fits f g where
  le := h.le
  rect {w} hw := by
    rw [rect_iff]
    simp only [scale]
    rw [← L.unary.map_hom_le_iff (tAssoc X k.Z _)]
    rw [rect_associate, hl.jet_spectator hw]
    exact L.unary.ten.lcyl_mono X ((k.rect_iff).mp (h.rect hw))

variable [HaveCompactArc] {χ : L.CompactPt}

omit [WindowCore] in
private lemma scale_sharp (X : B.R.N) {s : ℝ} (h : k.Sharp χ s) :
    (k.scale X).Sharp χ s where
  compl := by
    simp only [scale, (L.compactCalendar.tangent χ).lcyl]
    exact lcyl_compl _ h.compl _
  captures := by
    simp only [scale, (L.compactCalendar.tangent χ).lcyl]
    rw [← L.unary.ten.lcyl_top, ← L.unary.ten.lcyl_map]
    exact L.unary.ten.lcyl_mono _ h.captures
  split e d := by
    simp only [scale, ((L.evalRead_tangent _ e).good d).sp_lcyl]
    exact (h.split e d).lcyl _ _
  upper e d := by
    have g := (L.evalRead_tangent _ e).good d
    have e' := (L.evalRead _ e d).ten.lcyl_mono X (h.upper e d)
    rw [g.lcyl_mark, TensorPP.lcyl_sup, TensorPP.lcyl_map, TensorPP.lcyl_top,
      ← g.sp_lcyl] at e'
    exact e'

public theorem prior_of_positive [HaveCanSpec]
    (hq : q ∈ t.uses) (hp : p ∈ t.uses) (hne : q ≠ p)
    (hχ : χ.label = some p)
    {C : Profile.Cell L.K} (hC : L.Whole χ p C)
    {b ε δ : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ δ) (hε : t.mult * δ ≤ ε)
    (mass : 0 < L.unary.mass k.E) (sharp : k.Sharp χ (logPrime p * b + δ))
    (fit : ∀ {a}, 0 ≤ a → k.Fits (C.layer a) (C.layer (a+b))) :
    Nonempty (hl.PriorLift q p χ C b ε) := by
  have ht := hl.tape.mult_pos
  let w : NNReal := ⟨(t.mult * L.unary.mass k.E)⁻¹, by positivity⟩
  refine (k.scale (hl.wire w)).prior_of_kit hq hp hne hχ hC hb hd hε ?_
    (k.scale_sharp _ sharp) (fun ha => k.scale_fits _ (fit ha))
  change L.unary.mass (hl.ledger.T w ⊗ₒ k.E) = 1
  rw [L.unary.mass_tensor, hl.ledgerOK.mass]
  change t.mult * (t.mult * L.unary.mass k.E)⁻¹ * L.unary.mass k.E = 1
  rw [mul_comm t.mult (_⁻¹), mul_assoc, inv_mul_cancel₀ (mul_pos ht mass).ne']

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.PriorKit
