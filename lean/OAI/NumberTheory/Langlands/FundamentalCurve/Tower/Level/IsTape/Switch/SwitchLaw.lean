module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.Switch

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TightEval
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.Shows.RelayWalk
import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.RelayRule
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-! Each switch has the same properties as a PriorKit. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.Switch

open ArithmeticIntersections Arith _root_.Filter _root_.MeasureTheory Slot
open scoped Ac

attribute [local implicit_reducible] NNReal.toReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} {hl : L.IsTape l}
    {E X Y : B.R.N} {w u : NNReal}
    {q p : Nat.Primes} {χ : L.CompactPt} {δ : ℝ}
    {f g H : Profile L.K}

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveCompactArc]

variable (k : Switch hl χ E)

lemma full_split (g : Profile L.K) :
    Split L.unary.toRawPP (hl.tight g ◁ₐ k.β) (hl.backside g.tightWidth g k.K) where
  ker := by
    have le : g.mass ≤ g.tightWidth := le_rfl
    rw [← hl.backside_pre le, k.split.ker, hl.backside_bot le,
      hl.tight_kernel, L.unary.ten.cyl_bot]
  fills := hl.backside_fill le_rfl _ k.split.fills

lemma arrow (g : Profile L.K) :
    IsArrow L.unary.toRawPP (k.op g) :=
  relay_arrow _ _ (lcyl_compl _ k.compl _) (k.full_split g)

lemma carries (h : k.target + f ≤ g) :
    L.unary.image (k.op g) (L.unary.ten.cyl E (hl.kernel g.tightWidth f)) ≤
      L.unary.ten.cyl E (hl.kernel g.tightWidth (k.target+f)) := by
  have le : (k.target + f).mass ≤ g.tightWidth := Profile.mass_le_mass h
  apply rule L.unary k.compl (L.unary.map_aid _).le
  refine (L.unary.pre_mono _ (sup_le ?_ (k.rect f le))).trans ?_
  · exact L.unary.map_mono _ (le_sup_left.trans (hl.page_restrict h le_rfl k.K).le)
  · rw [← hl.backside_pre le, k.split.ker, hl.backside_bot le]

omit [WindowCore] in
lemma rb (g : Profile L.K) (x : L.unary.pred X) :
    χ.residue (hl.backside g.tightWidth g x) =
      L.unary.map (tBraid _ _).hom ((hl.arc χ.label).wCut g.tightWidth (g.fiber χ) x) := by
  rw [backside, (L.compactCalendar.tangent χ).map_iso]
  exact congrArg _ ((hl.arcLaws χ.label).jet le_rfl rfl x)

omit [WindowCore] in
lemma full_split' (g : Profile L.K) :
    Split L.unary.toRawPP (hl.tight g ◁ₐ k.β) (χ.residue (hl.backside g.tightWidth g k.K)) := by
  rw [rb]
  refine ((hl.arcLaws χ.label).shows (χ.endDate le_rfl)).split_flip (χ.integral_fiber g) ?_
  filter_upwards [L.ae_compactLaw χ.label] with y hy
  have e := k.split'
  rw [← hy] at e
  exact e ..

lemma residue (g : Profile L.K) :
    χ.residue (k.op g) = link L.unary.toRawPP (hl.tight g ◁ₐ k.α)
        (hl.tight g ◁ₐ k.β) (χ.residue (hl.backside g.tightWidth g k.K)) := by
  have t := L.compactCalendar.tangent χ
  have hc : IsCompl (χ.residue (L.unary.ten.lcyl (hl.tight g) k.P))
      (χ.residue (L.unary.ten.lcyl (hl.tight g) k.Q)) := by
    rw [t.lcyl, t.lcyl]
    exact lcyl_compl _ k.compl' _
  refine (relay_obs t.obs _ (lcyl_compl _ k.compl _) (k.full_split g) hc
    (k.full_split' g)).trans (relay_link _ hc (k.full_split' g) ?_)
  change _ ≤ χ.residue _
  rw [t.lcyl]
  have e := L.unary.ten.map_lcyl_le (aid (hl.tight g)) k.α ⊤
  rw [L.unary.ten.lcyl_top] at e
  exact e.trans (L.unary.ten.lcyl_mono _ k.capture)

lemma arrow' (g : Profile L.K) :
    IsArrow L.unary.toRawPP (χ.residue (k.op g)) := by
  rw [k.residue]
  exact arrow_link _ _ (k.full_split' g).fills (k.full_split' g).ker

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.Switch
