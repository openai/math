module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Printed.PageReady
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.PageRed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.PageTransport
public import OAI.NumberTheory.Langlands.Leaves
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Verse

/-! # Construct the output from inscribed forms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}

variable {F : Panel K (K.ord n) X.base.unop} {m : Metering K}

omit [Points k] in
theorem Kit.route_pullLegs {n' : ℕ} (s : (K.ord n').c ⟶ (K.ord n).c) :
    (K.route s).pullV = (K.H.pullLegs s).restrictScalars ℝ :=
  ContinuousLinearMap.ext fun v =>
    (K.route_pullV s v).trans (K.H.pullLegs_apply s v).symm

omit [Points k] in
theorem Kit.route_id :
    (K.route (𝟙 (K.ord n).c)).pullV = .id _ _ :=
  ContinuousLinearMap.ext K.id_pullV

variable {D' : Display k} {V : Setup D' P} {A : DisplayMap D D'}
variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

theorem Printed.verse [Points.HeightAPI k] [NeZero n]
    (f : Folio V U A X F m) {l} (h : Printed U X F m l) :
    Verse m X F V.ord (A.obj X) F l where
  engraves := h.inscribed
  mem := h.mem f

theorem Printed.ample [HaveOmega k] [IsSite D] [IsSite D']
    (f : Folio V U A X F m) {l} (h : Printed U X F m l)
    (hv : V.ord.Brackets) (hu : U.ord.Brackets) :
    l.Ample X where
  toReady := h.ready f.small
  good := f.small.good
  abundant := by
    have := f.small.good
    exact f.small.abundant hu
  redChart := f.redChart hv

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
