module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Clock.Tracks.ClockShort
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadLong
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ChamberLong
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ScopeBasic
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.Profile.Cell.CellOps

/-! # Calendar for tracking clocks -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [SurveyCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
open WireSys Grid WinRead

namespace Clock.Tracks
variable {c : T.Clock J} (h : c.Tracks y i)
include h

class Excesses : Prop where
  excess (R : Arith) : Excess R

variable [Excesses]

private theorem some (z : T.Z) (u v : (T.prod J).pred X) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, dist u v - ε < dist ((c.read z d).sp u) ((c.read z d).sp v) / d := by
  have small (x : (T.prod J).pred X) :
      ∀ᶠ w in 𝓝 z, dist x (T.actAt i (z⁻¹ * w) x) < ε/3 := by
    have ct : Continuous (fun w => dist x (T.actAt i (z⁻¹ * w) x)) :=
      continuous_const.dist ((T.continuous_actAt i x).comp (continuous_const.mul continuous_id'))
    exact ct.continuousAt.eventually (gt_mem_nhds (by simpa using (show 0 < ε/3 by positivity)))
  obtain ⟨U,_,_,sm,m⟩ := Profile.Cell.exists_mem ((small u).and (small v))
  obtain ⟨e,d,_,_⟩ := T.exists_diagonal y
  let P : T.Port y i := ⟨e,d,h.hi,U,m⟩
  have := Excesses.excess P.e.R
  obtain ⟨s,hs,ζ,hζ⟩ := ((eventually_gt_atTop 0).and (exists_long P.v.canSpec
    (F := P.e.F) P.e.emb u v (show 0 < ε/3 by positivity))).exists
  let w := P.addr ζ
  let p := c.read w s
  have hc (x : (T.prod J).pred X) (hx : dist x (T.actAt i (z⁻¹ * w) x) < ε/3) :
      dist (p.sp x) (p.sp (T.actAt i (z⁻¹ * w) x)) < s * (ε/3) := by
    refine lt_of_le_of_lt (((h.line w).good s).dist_sp ..) ?_
    rw [max_eq_left hs.le]
    exact mul_lt_mul_of_pos_left hx hs
  have rot := (h.warp_i z (z⁻¹ * w)).dist_sp s u v
  rw [one_mul, one_mul, mul_inv_cancel_left] at rot
  refine ⟨s, hs, ?_⟩
  rw [← rot, lt_div_iff₀ hs]
  have high : (dist u v - ε/3)*s ≤ dist (p.sp u) (p.sp v) :=
    (le_div_iff₀ hs).mp (by rw [show p = c.read (P.addr ζ) s from rfl,
      Same.dist_sp (h.same P ζ s)]; exact hζ)
  obtain ⟨hu,hv⟩ := sm (P.address.mem ζ)
  linarith only [high, hc u hu, hc v hv, dist_triangle4_right (p.sp u) (p.sp v)
    (p.sp (T.actAt i (z⁻¹*w) u)) (p.sp (T.actAt i (z⁻¹*w) v))]

private theorem many {K : Set T.Z} (hk : IsCompact K)
    (u v : (T.prod J).pred X) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d in atTop, ∀ z ∈ K,
      dist u v - ε ≤ dist ((c.read z d).sp u) ((c.read z d).sp v) / d := by
  let U (d : Set.Ioi (0 : ℝ)) :=
    {z | dist u v - ε < dist ((c.read z d).sp u) ((c.read z d).sp v) / (d:ℝ)}
  have op d : IsOpen (U d) :=
    isOpen_lt continuous_const ((h.tangents.cont _ u v).div_const _)
  have sub : K ⊆ ⋃ d, U d := by
    intro z _
    obtain ⟨d,g,l⟩ := h.some z u v he
    exact Set.mem_iUnion.mpr ⟨⟨d,g⟩,l⟩
  have mono : Monotone U := fun a b hab z hz =>
    lt_of_lt_of_le hz (h.tangents.mono z u v a.2 hab)
  obtain ⟨a,ha⟩ := hk.elim_directed_cover U op sub mono.directed_le
  filter_upwards [eventually_ge_atTop (a:ℝ)] with d hd z hz
  exact (lt_of_lt_of_le (ha hz) (h.tangents.mono z u v a.2 hd)).le

theorem calendar : Calendar c.read (T.const y) c.res where
  lines := h.line
  tangent := h.tangent
  continuous_val t := h.cont t _ _ _ _ continuous_fst continuous_snd.fst
    (fun _ k => by fun_prop) (fun k => by fun_prop)
  continuous_residue := h.tangents.continuous
  matching hk := h.tangents.matching hk
  short hk := h.tangents.short hk
  long hk := long_of_dist (fun z => (h.line z).good) (h.many hk)

omit [Excesses] in
theorem scope : Scope (kappa T.K) c.read :=
  Scope.of_fixed h.line
    (fun _ _ t => h.cont t _ _ (fun _ => id) (fun _ => id) continuous_const continuous_id'
      (fun _ _ => continuous_const) (fun _ => continuous_const))
    (fun _ _ t => (h.cont t _ _ (fun _ => id) (fun _ => id) continuous_id' continuous_const
      (fun _ _ => continuous_const) (fun _ => continuous_const)).measurable)

end Clock.Tracks
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
