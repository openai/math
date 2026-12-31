module

public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryPage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Focus.Path.Realized.FocusOpen
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryConst

/-! Focusing path for a unary tape. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}


variable (q : Nat.Primes)

@[instance_reducible]
def path : Focus.Path L.unary hl.wire (Profile L.K) where
  H := L.constants
  r := t.mult
  rad := hl.rad q
  k := hl.kernel
  focus w := l.source.focusing w 1

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]


include hl

omit [B.R.NeutralTensor] in
theorem cheap [FocusSlopeAPI] (hu : 0 < u) {ε} (he : 0 < ε) :
    ∀ᶠ f in l.source.focusing u 1, Focus.Cheap u t.mult f.mass ε (t.T u) (l.kernel u f) :=
  Focus.eventually_cheap hl.source_good.toRankLaws hl.source_good.focusSlope hu he

theorem realized [FocusSlopeAPI] :
    (hl.path q).Realized (F := B.R.nInclT) L.D.sub.incl where
  neutral X := X.property
  clear := (L.const_iff _).mp
  pos := hl.tape.mult_pos
  wide := hl.ledgerOK.mass
  ne hu := KernelSource.CanFocus.neBot hl.source_good.canFocus hu 1
  cheap hu _ he := by
    filter_upwards [hl.cheap hu he] with f hf
    use f.mass
    change Focus.Cheap _ _ _ _ _ (L.D.sub.incl (hl.kernel _ _))
    rw [hl.onWires.incl_kernel]
    exact hf

/-- One packet at a focused profile approximates cutting just
by the input cylinder modulo that denominator. -/
theorem focused (hu : 0 < u) (x : L.unary.pred X) {ε} (he : 0 < ε) :
    ∀ᶠ f in l.source.focusing u 1, dist ((hl.page f).jet u x)
      (L.unary.ten.cyl (hl.wire u) x ⊔ (hl.page f).den u X) ≤ t.mult * f.mass * ε := by
  obtain ⟨U,hU,c,hc,h⟩ := hl.generic.thin (wire_core x) ε he
  filter_upwards [l.source.eventually_focus u hU hc,
    (l.source.aims_focusing u 1).mass_lt tendsto_const_nhds hu] with f hf hw
  simp only [id_eq] at hw
  have ht : (f - 0).Thin U c 1 := by
    rw [tsub_zero]
    exact ⟨fun z hz => by simpa using hf.support hz, hf.le⟩
  have i := h (P₀ := .tape) (show 0 ≤ f from bot_le) hw.le ht
  have v : Jet.Port.tape (L := r) |>.Valid u := u.property
  have g := (wire_core x).act_one
  rw [tsub_zero, hl.generic.layer_zero v, grCut, hl.generic.D_zero v, inf_top_eq, g] at i
  rw [← L.D.sub.incl.dist_app, hl.inclPageJet hw.le, L.D.sub.incl.app_sup,
    WireSys.Emb.app_cyl, hl.inclDen, B.R.wires_cyl]
  exact i

theorem thin (x : L.unary.pred X) : (hl.path q).Thin x (fun u => hl.sections u x) := by
  intro ε he
  filter_upwards [eventually_gt_atTop 0] with u hu
  refine ⟨hl.onWires.sections_const _ x, ?_⟩
  filter_upwards [hl.focused hu x he,
    (l.source.aims_focusing u 1).mass_lt tendsto_const_nhds hu] with f hf hw
  have h := hl.holds_page f
  refine (gap_mono_left (h.sections_le hw.le x) _).trans ((gap_le_rdist ..).trans ?_)
  change _ ≤ (L.unary.mass (hl.ledger.T u) - rk ((hl.page f).K u)) * ε
  rw [h.rk_K hw.le, h.mass, mul_sub, sub_sub_cancel]
  exact hf

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
