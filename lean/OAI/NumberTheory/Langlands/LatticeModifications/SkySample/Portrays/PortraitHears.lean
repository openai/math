module

public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.Portrays.Portrait
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleMarker
public import OAI.NumberTheory.Langlands.Voice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.GigSung

/-! A portrait hears the specialized solar flag. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.SkySample

open CategoryTheory.Langlands

open ArithmeticIntersections Arith EN FundamentalCurve ArithmeticShtukas

variable {R : Arith} [Coherent R] {K : LabelKit} {N : Sky K R}
variable [EvalRank] [GenericKit.{0}]
variable {v : R.Place} [SlopeTensor R] [NeutralTensor R] [v.Central] [v.canSpec.Good]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)]
section
variable [HaveSys]
variable {s : SkySample v C} {S : R.wires.Sub} [S.sys.Complete]
  (G : GLift N) (t : PosReal) {r : Still S.sys s.projection}

public lemma Portrays.flag (hs : s.Portrays r) {A} (x : State N.gen A)
    (f : S.sys.Flag ((G.regs t).onNeutral A)) (hf : S.incl.flag f = G.flag t x) :
    r.flag f = G.sampleFlag t s.h s.e s.k v.canSpec x := by
  have h (u) : (G.flag t x).ge u = S.incl (f.ge u) := by rw [← hf]; rfl
  apply Score2.ext
  funext u
  change r.genCut (f.ge u) = v.canSpec.spGen s.h.toLocalExact (G.row t A).bdl ((G.flag t x).ge u)
  rw [h]
  exact hs _

end

variable [VelocityKit.{0}] [HaveSun]
variable {B : Base} [SlopeTensor B.R] [B.R.Full] {T : Tower B} [Evaluators T.K] {d : Donor T.K}
  [(B.prime d.p).Central] [T.D.sub.sys.Complete] [Subsingleton (Eval C)]

public lemma Portrays.hears {N : Sky K B.R} (G : GLift N) (t : PosReal)
    {s : SkySample (B.prime d.p) C} {w : Gig d s.projection}
    (hs : s.Portrays w.still)
    (hr : G.SampleRay t s.h s.e s.k (B.prime d.p).canSpec) :
    w.Hears G t s.e (G.vocalAt t s).draw := by
  intro A x f hf u _
  rw [hs.flag G t x f hf]
  exact (hr A x u).symm

end OAI.NumberTheory.Langlands.LatticeModifications.SkySample
