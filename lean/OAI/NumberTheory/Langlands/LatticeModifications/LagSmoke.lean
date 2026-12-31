module

public import OAI.NumberTheory.Langlands.Voice
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.VocalScore
public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.Portrays.Portrait
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.WireSys.FlagSpec
import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.Portrays.PortraitHears
import OAI.NumberTheory.Langlands.VoiceSound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.SampleRay
import OAI.NumberTheory.Langlands.Tits

/-!
Cost of a horizontal specialization versus an actual velocity,
from rays at infinity.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open ArithmeticIntersections Arith EN _root_.Filter _root_.Topology ArithmeticShtukas

variable [GenericKit.{0}] [VelocityKit.{0}] [BT.AptAPI.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C]
variable {K : LabelKit}

attribute [local instance] BT.Flat.cat

theorem Vocal.Good.tendsto_score
    {R : KitRep K (FB C)} {G : Geo K} {V : Vocal R G}
    (h : V.Good) {A : Lab K} (x : Score2 (Sb (R.fiber.wire A)))
    (y : RayBeam (State G A)) (f : ℝ → State G A)
    (hx : ∀ t, ((R.base A).velocity x).ray 0 t = V.draw (f t)) :
    Tendsto (fun t => dist (f t) (y.point t) / t) atTop (𝓝 (dist x (V.score y.dir))) := by
  rw [← (R.base A).velocity.dist_eq]
  refine (Tits.tendsto_ratio _ _ 0 (V.draw 0)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [hx, h.ray, (h.isometry A).dist_eq, y.dir_ray ht]

theorem SkySample.Portrays.tendsto_score
    [HaveSun] [EvalRank] {R : Arith} [R.Full] [SlopeTensor R]
    {v : R.Place} [v.Central] [TensorMeasured (FG C)] [Subsingleton (Eval C)]
    {s : SkySample v C} {S : R.wires.Sub} [S.sys.Complete]
    {r : Still S.sys s.projection} (hs : s.Portrays r)
    {N : Sky K R} (G : GLift N) [G.Good] {A : Lab K}
    (x : State N.gen A) (a : S.sys.Flag ((G.regs 1).onNeutral A))
    (ha : S.incl.flag a = G.flag 1 x) (y : RayBeam (State (N.fiber s.e) A)) :
    Tendsto (fun t => dist (N.fiberSun s.e (dilate t x)) (y.point t) / t)
      atTop (𝓝 (dist (r.flag a) ((G.vocal s).score y.dir))) := by
  refine (G.vocal_good s).tendsto_score _ y (fun t => N.fiberSun s.e (dilate t x)) ?_
  intro t
  rw [hs.flag G 1 x a ha]
  exact (G.sample_ray 1 s.h s.e s.k _ x t).symm

end OAI.NumberTheory.Langlands.LatticeModifications
