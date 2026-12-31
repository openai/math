module

public import OAI.NumberTheory.Langlands.LatticeModifications.Physical
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Aspirant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.SampleRay

/-! # Getting the uniform sponsor from actual arithmetic

Calibration gives a common length rate; the neutral thermometer
marks all vocals by the sample-ray theorem. These are the inputs
for the abstract Aspirant criterion of a nonspecific sponsor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

open Compression Rates Supply
variable [VelocityKit.{0}]

namespace Atrium

open CategoryTheory.Langlands

variable [EvalRank]
variable (W : Atrium S) [W.Physical] [W.f.lift.Good]

private theorem aspirant_at
    (p : Nat.Primes) {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {e : (W.B.prime p).Eval} {V : TFun W.B.R.N (FB C)} {v}
    (h : W.Landed p e V v) :
    (W.post p e (V := V) v).Aspirant (W.f.lift.thermometer 1)
      (cLen (W.f.sky.gen.pull (W.R 1)) 1) W.f.tuner := by
  let := W.center p
  obtain ⟨s, hs⟩ := h
  have member := (Physical.ready (W := W) p).member s hs
  have scale := (W.B.prime p).nSampleGen_scales s.h.toLocalExact s.e s.k
  refine ⟨rfl, member.toValid, ((W.calibrated p).thermal 1 s.e).cLen_eq.symm, scale, ?_⟩
  exact fun L => W.f.lift.marks_sampleMeter 1 s.h s.e s.k L

theorem fund_mass (p e) : (W.o p e).sys.mass = len W.B.R.N := by
  have scale : (W.o p e).fiber.toAF.Scales 1 :=
    (W.aspirant_at p (Physical.landed p e)).scale
  funext X
  calc
    _ = len _ ((W.o p e).fiber X) := WireSys.mass_ofCategory ..
    _ = _ := (scale.len_mul X).trans (one_mul _)

theorem fund [AgencyAPI] : W.Funded where
  sponsor := ArchFlash.sponsor S (W.f.lift.thermometer 1)
    (cLen (W.f.sky.gen.pull (W.R 1)) 1) W.f.tuner (by
      rintro _ ⟨p, e⟩
      exact W.aspirant_at p (Physical.landed p e))

end Atrium
end OAI.NumberTheory.Langlands.LatticeModifications
