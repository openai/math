module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TightEval
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.PriorKit.PriorShift
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.Shows.RelayWalk
import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.RelayRect
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-! Residue of shift and control of defect. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.PriorKit
open Slot
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open ArithmeticIntersections Arith _root_.Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} {hl : L.IsTape l} (k : PriorKit hl)
    {X Y : B.R.N} {w u : NNReal}
variable {q p : Nat.Primes} {f g : Profile L.K}

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
open _root_.MeasureTheory

variable [HaveCompactArc] [HaveCanSpec]
    {k} {χ : L.CompactPt} {s : ℝ} (hk : k.Sharp χ s)

omit [WindowCore] [HaveCanSpec] in
lemma residue_rect (x : L.unary.pred X) (y : L.unary.pred Y) :
    χ.residue (L.unary.ten.rect x y) = L.unary.ten.rect (χ.residue x) (χ.residue y) := by
  have h := L.compactCalendar.tangent χ
  apply eq_of_le_of_rk_ge
  · rw [TensorPP.rect, TensorPP.rect, ← h.cyl, ← h.lcyl]
    exact h.obs.sp_inf_le ..
  · rw [L.unary.rk_rect, h.rank, h.rank, h.rank, L.unary.rk_rect]

omit [WindowCore] [HaveCanSpec] in
private lemma rb (g : Profile L.K) (x : L.unary.pred X) :
    χ.residue (hl.backside g.tightWidth g x) =
      L.unary.map (tBraid _ _).hom ((hl.arc χ.label).wCut g.tightWidth (g.fiber χ) x) := by
  rw [backside, (L.compactCalendar.tangent χ).map_iso]
  exact congrArg _ ((hl.arcLaws χ.label).jet le_rfl rfl x)

include hk

omit [WindowCore] [HaveCanSpec] in
lemma Sharp.residue_split (g : Profile L.K) :
    Split L.unary.toRawPP (hl.tight g ◁ₐ k.β) (χ.residue (hl.backside g.tightWidth g k.K)) := by
  rw [rb]
  refine ((hl.arcLaws χ.label).shows (χ.endDate le_rfl)).split_flip (χ.integral_fiber g) ?_
  filter_upwards [L.ae_compactLaw χ.label] with y hy
  have e := hk.split
  rw [← hy] at e
  exact e ..

omit [HaveCanSpec] in
lemma Sharp.residue_shift (q : Nat.Primes) (f g : Profile L.K) :
    χ.residue (k.shift q f g) =
      link L.unary.toRawPP (hl.rad q f.tightWidth g.tightWidth ⊗ₐ k.α)
        (hl.tight g ◁ₐ k.β) (χ.residue (hl.backside g.tightWidth g k.K)) := by
  have t := L.compactCalendar.tangent χ
  have hc : IsCompl (χ.residue (L.unary.ten.lcyl (hl.tight g) k.P))
      (χ.residue (L.unary.ten.lcyl (hl.tight g) k.Q)) := by
    rw [t.lcyl, t.lcyl]
    exact lcyl_compl _ hk.compl _
  refine (relay_obs t.obs _ (lcyl_compl _ k.compl _) (k.tight_split g) hc
    (hk.residue_split g)).trans (relay_link _ hc (hk.residue_split g) ?_)
  change _ ≤ χ.residue _
  rw [t.lcyl]
  set r' := hl.rad q f.tightWidth g.tightWidth
  have e := L.unary.ten.map_lcyl_le r' k.α ⊤
  rw [L.unary.ten.lcyl_top] at e
  exact e.trans (L.unary.ten.lcyl_mono _ hk.captures)

omit [HaveCanSpec] in
lemma Sharp.residue_arrow (q : Nat.Primes) (f g : Profile L.K) :
    IsArrow L.unary.toRawPP (χ.residue (k.shift q f g)) := by
  rw [hk.residue_shift]
  exact arrow_link _ _ (hk.residue_split g).fills (hk.residue_split g).ker

lemma Sharp.error (h : k.Fits f g) (hq : q ∈ t.uses) (hv : some q ≠ χ.label)
    {m : L.CompactPt → ℝ} (im : Integrable m (L.compactLaw χ.label))
    (hm : ∀ᵐ y ∂(L.compactLaw χ.label),
      m y ≤ max ((g.fiber χ) y - max s 0) 0 * L.unary.mass k.E) :
    rk (L.unary.ker (χ.residue (k.shift q f g))) ≤
      t.mult * (f.mass * L.unary.mass k.E - ∫ y, m y ∂(L.compactLaw χ.label)) := by
  let J := χ.residue (hl.backside g.tightWidth g k.K)
  let v := hl.rad q f.tightWidth g.tightWidth
  let D := χ.residue (hl.kernel g.tightWidth f)
  have e : L.unary.map (hl.tight g ◁ₐ k.α) (L.unary.ten.cyl k.E D) ≤ J := by
    have e' := (L.compactCalendar.tangent χ).obs.mono (h.rect (w := g.tightWidth) le_rfl)
    apply le_trans _ e'
    change _ ≤ χ.residue _
    rw [residue_rect, ← L.unary.ten.rect_top]
    exact (L.unary.ten.map_wl_rect_le ..).trans (L.unary.ten.rect_mono le_rfl hk.captures)
  have eu : L.unary.map (hl.tight g ◁ₐ k.α) ⊤ ≤ J ⊔ L.unary.map (v ⊗ₐ k.α) ⊤ := by
    have cov : D ⊔ L.unary.map v ⊤ = ⊤ :=
      (hl.skid_residue hq χ hv).covers (Profile.mass_le_mass h.le)
    rw [← L.unary.ten.cyl_top, ← cov, L.unary.ten.cyl_sup, L.unary.map_sup,
      L.unary.ten.cyl_map, L.unary.ten.cyl_top, ← L.unary.map_seq, ← tMap_seq,
      Mor.seq_aid, Mor.aid_seq]
    exact sup_le_sup e le_rfl
  have A := hl.arcLaws χ.label
  have H : t.mult * (∫ y, m y ∂(L.compactLaw χ.label)) ≤
      rk (L.unary.ran (χ.residue (k.shift q f g))) := by
    rw [hk.residue_shift, ran_link]
    refine le_trans ?_ (rk_mono (L.unary.pre_mono _ (sup_le le_sup_left eu)))
    rw [rb, ← A.mult]
    apply (A.shows (χ.endDate le_rfl)).read_lower (χ.integral_fiber g) _ (s := s) _ im
    · filter_upwards [hm] with y hy
      rwa [((L.compactCalendar.tangent y).good _).rk_mark,
        max_eq_left (g.fiber_nonneg χ y)]
    · filter_upwards [L.ae_compactLaw χ.label] with y hy
      have up := hk.upper
      rw [← hy] at up
      exact up ..
  rw [mul_sub, ← mul_assoc, le_sub_iff_add_le]
  refine (add_le_add le_rfl H).trans ?_
  have e' : L.unary.mass (hl.tight f) = t.mult * f.mass := hl.ledgerOK.mass _
  simp only [RankPP.rk_eq]
  rw [L.unary.len.ker_add_ran, arrow_len (hk.residue_arrow q f g)]
  change L.unary.mass (_ ⊗ₒ _) ≤ _
  rw [L.unary.mass_tensor, e']

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.PriorKit
