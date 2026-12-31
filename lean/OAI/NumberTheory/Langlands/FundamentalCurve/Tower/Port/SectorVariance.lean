module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSectorMean.SectorH
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowForecast
import OAI.NumberTheory.Langlands.FundamentalCurve.Mesh.MeshVariance
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Good.GridBasic
import OAI.NumberTheory.Langlands.BaseAmbient

/-! Variance: sector means imply all generator values pointwise. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal


namespace Port

open Combinatorics.Langlands

variable [StageCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
variable (P : T.Port y i) (A : T.Atlas) [A.Valid]
    {w u : NNReal} {d : T.Z → ℝ} {f : Profile T.K}
open Ledger WireSys


omit [B.Valid] [T.Valid] [StageCore] [SecondCountableTopology T.K] in
private theorem law_pos : P.law.IsOpenPosMeasure := by
  let v := P.v
  let m := ENNReal.ofReal v.weight
  have : NeZero m := ⟨(ENNReal.ofReal_pos.mpr v.weight_pos).ne'⟩
  exact ⟨fun _ h n => mul_ne_zero (NeZero.ne m) (h.measure_pos v.law n).ne'⟩

open Grid WinRead

variable {S : WireSys B.R.N} {b : T.PortBeacon S} {e : S.Emb (T.prod J)}
    (l : b.Levelled) (k : b.BeamLaw e i)
    {α β : Type} (h : α → S.pred X) (hh : ∀ a, (T.const y).mem (e (h a)))
    (v : β → T.unary.pred X)
    {s : ℝ}

variable [HaveSectorMean]
include l k hh

private theorem twin (hs : 0 ≤ s) (t : LatExpr (Grid α β)) :
    Mesh.Twin P.law P.addr
      (fun ζ => (P.read ζ s).voids 1 t (fun a => e (h a)) (fun a => T.axis y (v a)))
      (fun z => b.forecast z s t h v) := by
  apply Mesh.twin P.address.continuous (chamber_voids ..) (l.regular ..).1
    (fun _ => div_nonneg (gap_nonneg ..) zero_le_one) (fun _ => l.nonneg ..)
  intro D m
  let V : Profile.Cell T.K :=
    ⟨D ∩ P.U, m.inter P.U.measurableSet_coe,
      P.U.compact.of_isClosed_subset isClosed_closure
        (closure_mono Set.inter_subset_right)⟩
  have ae : ∀ᵐ ζ ∂P.law, P.addr ζ ∈ P.U :=
    P.mp.quasiMeasurePreserving.ae (ae_restrict_mem P.U.measurableSet_coe)
  have cover : (P.addr ⁻¹' D) =ᵐ[P.law] (P.addr ⁻¹' V) :=
    ae.mono fun ζ hz => propext ⟨fun h => ⟨h,hz⟩, And.left⟩
  obtain ⟨A,va,unit⟩ := HaveAtlas.valid T
  let w : NNReal := ⟨(V.layer s).mass, Profile.mass_nonneg _⟩
  have sec := HaveSectorMean.sector P A (fun a => e (h a)) v (w := w) (V := V) rfl hh
    (fun _ => And.right) hs t
  have hor := k.sector A hs (w := w) (V := V) rfl t h v
  rw [← integral_map P.mp.measurable.aemeasurable
    (f := fun z => b.forecast z s t h v) (l.regular ..).1.aestronglyMeasurable,
    (P.mp.restrict_preimage m).map_eq, Measure.restrict_restrict m,
    Measure.restrict_congr_set cover]
  rw [A.mult, one_mul] at hor
  exact sec.symm.trans hor

variable [SlopeTensor P.e.R]

private theorem exact_nonneg (hs : 0 ≤ s) (ζ : P.Pt) (t : LatExpr (Grid α β)) :
    (P.read ζ s).voids 1 t (fun a => e (h a)) (fun a => T.axis y (v a)) =
      b.forecast (P.addr ζ) s t h v := by
  have one : 0 < (1:ℝ) := zero_lt_one
  have g (x : P.Pt) : (P.read x s).Good (1*s) := by rw [one_mul]; exact (P.line _).good _
  rw [← l.end_eq, ← Grid.end_eq _ _ _ _ _ (g ζ)]
  have ht (x : P.Pt) := Grid.tight (r := P.read x) (chamber_square x P.v.canSpec (F := P.e.F) P.e.emb)
    (P.line x).good hs one t (fun a => e (h a)) (fun a => T.axis y (v a))
  simp only [one_mul] at ht
  have mass : S.mass X = (T.prod J).mass X := e.mass_eq _
  rw [← mass] at ht
  have := P.law_pos
  apply Mesh.variance P.address.continuous ht (fun z => l.tight hs z t h v)
    (fun u => P.twin l k h hh v hs (addMark t u))
  rw [← both_app e h, ← both_app (T.axis y) v]
  apply P.twin l k _ _ _ hs
  rintro (⟨_ | _,a⟩)
  · rw [both, Emb.app_cyl]
    exact (T.const y).cyl _ (hh _)
  · rw [both, Emb.app_lcyl]
    exact (T.const y).lcyl _ (hh _)

theorem exact_grid (ζ : P.Pt) (s : ℝ) (t : LatExpr (Grid α β)) :
    (P.read ζ s).voids 1 t (fun a => e (h a)) (fun a => T.axis y (v a)) =
      b.forecast (P.addr ζ) s t h v := by
  rcases le_total 0 s with hs | hs
  · exact P.exact_nonneg l k h hh v hs ζ t
  · rw [((P.line ζ).good s).voids_zero hs]
    exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ((l.regular ..).2 _) <|
      Eventually.of_forall fun j => (((l.sm j).good _).voids_zero
        (mul_nonpos_of_nonneg_of_nonpos (b.heatAt_pos j _).le hs) ..).symm

end Port
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
