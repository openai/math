module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumCore

/-! Physical registration. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}]

namespace Vestibule

variable (W : Vestibule S) (p : Nat.Primes)
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

/-- Registration at an actual sample, at all three indices (evaluation,
functor on neutral wires, and vocal) simultaneously. -/
inductive Registered [(W.B.prime p).Central] :
    (e : (W.B.prime p).Eval) → (V : TFun W.B.R.N (FB C)) →
      Vocal (W.f.rep.seq V.core) (W.fiber p e) → Prop
  | mk (s : SkySample (W.B.prime p) C) (hs : s.Actual) :
      Registered s.e s.projection (W.f.lift.vocal s)

/-- Registration, with our chosen center. -/
abbrev Landed :=
  letI := W.center p
  W.Registered (C := C) p

end Vestibule

variable [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]

namespace Atrium

variable (W : Atrium S)

/-- Physical content. The Fleet at each prime has its Ready laws.
Each actor really comes from a sample. -/
class Physical : Prop where
  ready (p) : letI := W.center p; W.f.Ready p
  landed (p e) : W.Landed p e (W.o p e).cast (W.vocal p e)

variable [W.Physical]

theorem calibrated (p) : W.f.Calibrated p := by
  let := W.center p
  exact (Physical.ready (W := W) p).calibrated

theorem rigorous (p) : (W.fleet p).Rigorous := by
  let := W.center p
  exact (Physical.ready (W := W) p).rigorous

theorem member (p e) : (W.fleet p).Member (W.singer p e) := by
  let C := (W.o p e).C
  suffices ∀ e' (V : TFun W.B.R.N (FB C)) v, W.Landed p e' V v →
      (W.fleet p).Member (W.vocalist p e' (V := V) v) from
    this e (W.o p e).cast (W.vocal p e) (Physical.landed p e)
  let := W.center p
  rintro _ _ _ ⟨s, hs⟩
  exact (Physical.ready (W := W) p).member s hs

omit [VelocityKit] [W.Physical] in
private theorem deployed_aux (p : Nat.Primes)
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {e} {V : TFun W.B.R.N (FB C)} {v} (h : W.Landed p e V v) :
    letI := W.center p
    ∃ s : SkySample (W.B.prime p) C, s.Actual ∧ s.e = e ∧
      s.projection = V ∧ W.f.soloist s = W.vocalist p e (V := V) v := by
  obtain ⟨s, hs⟩ := h
  let := W.center p
  exact ⟨s, hs, rfl, rfl, rfl⟩

/-- In particular one can treat `singer` as exactly a Festival soloist. -/
theorem deployed (p e) :
    letI := W.center p
    ∃ s : SkySample (W.B.prime p) (W.o p e).C, s.Actual ∧ s.e = e ∧
      s.projection = (W.o p e).cast ∧ W.f.soloist s = W.singer p e :=
  W.deployed_aux p (Physical.landed p e)

end Atrium
end OAI.NumberTheory.Langlands.LatticeModifications
