module

public import OAI.NumberTheory.Langlands.LatticeModifications.Airport
public import OAI.NumberTheory.Langlands.Low.Road
public import OAI.ArithmeticGeometry.Langlands.WindowDescentAPI.WindowDescent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PortableRepairAPI.RepairAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Comparison.LocalComparison
public import OAI.NumberTheory.Langlands.LocalWindow
public import OAI.NumberTheory.Langlands.UFrame.RepeatExact
public import OAI.NumberTheory.Langlands.ULPlan.Complete
public import OAI.NumberTheory.Langlands.RealizesBL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalN
public import OAI.NumberTheory.Langlands.UFrame.Spool
import OAI.NumberTheory.Langlands.UFrame.Foundation
import OAI.NumberTheory.Langlands.CoversRaw
import OAI.NumberTheory.Langlands.STFun.LocalTensor.SampleRealized
import OAI.NumberTheory.Langlands.Low.RoadHelpers
import OAI.NumberTheory.Langlands.SpoolSupply
import OAI.NumberTheory.Langlands.Low.Riser

/-!
# Constructing airports

At any finite-prime evaluation take the countably incomplete point-mass
ultrapower and spooled projection. Then apply the road theorem.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.AirportProof

open ArithmeticGeometry.Langlands CategoryTheory.Langlands

open ArithmeticIntersections Arith

variable [GenericKit.{0}] [HaveSys] [Low.Road]
variable {B : Base} [Full B.R] [SlopeTensor B.R]
variable {p : Nat.Primes} [(B.prime p).Central]

local notation "S" => SpoolData.length B.R.N

omit [GenericKit] [HaveSys] [Low.Road] [B.R.SlopeTensor] in
private theorem rankOp : Spigot.IsRank (S).op.mass where
  nonneg := (S).op.nonneg
  iso i := (len B.R.N).iso i.unop.symm
  bip := (S).op.add
  tensor := (S).op.mul

@[expose] public def HasRote
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {I : Type} (U : UFrame I)
    (G : TFun (U.spool fun _ => S) (FB C)) : Prop :=
  Low.Ready U S G →
    ∀ [Wires.ExtensionKit.{0,0}] {T : Store.{0}} {D : ChartBook T}
      {N : Ac.{0}} [Tensor N] {P : PackOn D N} {J : TFun N B.R.N}
      (d : Low.Deployment U S G P J) {w} (hw : 0 < w),
      (d.L.B.R.port hw).active.Rote d.L.enter

private theorem of_ready
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    [StarTensor C] [WindowTensor C] [LengthComplete C]
    (s : SkySample (B.prime p) C) (act : s.Actual)
    {I : Type} (U : UFrame I) [U.CI]
    (G : TFun (U.spool fun _ => S) (FB C))
    (harrier : ∀ [Wires.ExtensionKit.{0,0}] {T : Store.{0}} {D : ChartBook T}
      {N : Ac.{0}} [Tensor N] {P : PackOn D N} {J : TFun N B.R.N}
      (d : Low.Deployment U S G P J),
      Harrier B.R (B.prime p) P J s d.L)
    (spools : ∀ {N : Ac.{0}} [Tensor N] (j : TFun (U.spool fun _ => S) N)
      (enter : TFun B.R.N N) (F : TFun N (FB C)),
      Function.Surjective j.obj → (U.spoolDiagonal S).seq j = enter →
      j.seq F = G → Spools B.R (B.prime p) enter s F)
    (rote : HasRote (B := B) U G)
    (dia : (U.spoolDiagonal S).seq G = s.projection)
    (h : Low.Ready U S G) :
    Nonempty (Airport B p s.e) := by
  refine ⟨{ C, s, site := rfl, actual := act, attained := ?_, land := ?_ }⟩
  · rw [← dia]
    exact Low.gen_pre_attained G h.attained _
  · intro _ _ _ _ _ _ P J hp
    obtain ⟨d⟩ := Low.Road.land U S G h P J hp
    refine ⟨d.L, d.cast.trans dia, harrier d,
      spools _ _ _ d.surj d.diagonal d.along, d.exhibits, rote h d,
      d.rank_enter h, d.complete, d.pulls, d.routes, fun hs => ?_⟩
    have h' := U.op_spool_supply (fun _ => S) (fun _ => rankOp) (fun _ => hs)
    exact h'.ofSurj d.adapter.op (d.rank_adapter h) d.surj

open _root_.MeasureTheory

variable [WindowDescentAPI] [PortableRepairAPI] [Serre.Available.{0}]
variable [LocalLimitsKit.{0,0}] [WindowLimitsKit.{0,0}]
variable [B.Valid]
local notation "V" => B.prime p

public theorem airport_at
    (e : (V).Eval) [(V).Comparison]
    [st : StarTensor (V).Tors] [wt : WindowTensor (V).Tors] (root : WindowRoots B.R V st wt)
    {I : Type} (U : UFrame I) [U.CI]
    (double : DoubleFlight U)
    (rote : let E := e.asLocal
            letI := U.evalLimit_subsingleton E
            HasRote (B := B) U (U.lowSpool E S (V).formalN ((V).evlen_formalN E)))
    (sizes : ∀ r : ℝ, 0 ≤ r → ∃ X, len B.R.N X = r)
    (realizes : (U.localTensor_repeatST (Measure.dirac e.asLocal)).RealizesBL) :
    Nonempty (Airport B p e) := by
  let E := e.asLocal
  let := U.evalLimit_subsingleton E
  let s : SkySample V (U.evalLimit E) :=
    ⟨e, _, U.localTensor_repeatST (Measure.dirac E), U.len_specialize E⟩
  have act : s.Actual := fun _ x => s.h.emb_realized e s.k realizes x
  let f := (V).formalN
  have k := (V).evlen_formalN E
  apply of_ready s act U (U.lowSpool E S f k) (fun d => .road root U double e d)
    (fun j _ F => Spools.point_mass U e F j) rote (U.lowSpool_diagonal E S f k)
  exact {
    sizes
    ranks := U.len_lowSpool E S f k
    covers := U.lowSpool_covers E S f k (B.covers_formalN p)
    ae := U.lowSpool_congr_ae E S f k
    attained := U.formal_port_attained V E
  }

end OAI.NumberTheory.Langlands.LatticeModifications.AirportProof
