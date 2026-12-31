module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.PageLeaf
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.SealBridge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.PatternBridge

/-! # Proposed lifts transport -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}

variable {F : Panel K (K.ord n) X.base.unop} {m : Metering K}
variable [Points.HeightAPI k] [NeZero n]

theorem Printed.mem [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]
    {D' : Display k} {V : Setup D' P} {A : DisplayMap D D'}
    (f : Folio V U A X F m) {l} (h : Printed U X F m l)
    {t p} (ha : Aligned V.ord (A.obj X) F m t p) : (t,p) ∈ l.domain :=
  (h.domain _).mpr (f.sealed ha)

variable {n' : ℕ} {K' : Kit k}
variable {D' : Display k} {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
  {U' : Setup D' P'} {X' : D'.Test} {F' : Panel K' (K'.ord n') X'.base.unop} {m' : Metering K'}
variable {A : DisplayMap D' D} {u : Route K K' n n'} {φ : P →ₗ[ℝ] P'}

theorem Bridge.transports [NeZero n'] [HaveOmega k]
    [IsOrderedAddMonoid P'] [IsOrderedModule ℝ P']
    (b : Bridge X F m X' F' m' A u)
    (g : Page U X F m) (g' : Page U' X' F' m')
    {l l'} (h : Printed U X F m l) (h' : Printed U' X' F' m' l')
    (c : U.Compare U' A φ) :
    l.Transports l' c u.pullV := by
  have mem {a} (ha : a ∈ l.domain) : (u.pullT a.1, φ a.2) ∈ l'.domain :=
    (h'.domain _).mpr ⟨_, b.seal g g' c (h.stampOk ha)⟩
  exact {
    forms v := b.inscription g g' h.inscribed h'.inscribed c.mapping v
    domain := mem
    emit ha := g'.seal_unique (b.seal g g' c (h.stampOk ha)) (h'.stampOk (mem ha))
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
