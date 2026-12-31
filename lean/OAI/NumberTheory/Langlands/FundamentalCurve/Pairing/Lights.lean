module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Florid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Enabled
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.AlignMap
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.ChartBridge

/-! Transport alignment for lights. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions

variable {k : Type} [Field k] [Points k] {K : Kit k} {m : Metering K}
variable [Points.HeightAPI k]

lemma Aligned.bridge
    {n n' : ℕ} [NeZero n] [NeZero n']
    {D D' : Display k}
    {P P' : Type} [AddCommGroup P] [Module ℝ P] [AddCommGroup P'] [Module ℝ P']
    [Lattice P] [Lattice P'] [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]
    {L : Orders D P} {L' : Orders D' P'} [L.Law]
    {X : D.Test} {X' : D'.Test}
    {F : Panel K (K.ord n) X.base.unop}
    {F' : Panel K (K.ord n') X'.base.unop}
    {A : DisplayMap D' D} {φ : P →ₗ[ℝ] P'} {u : Route K K n n'}
    {t p} (h : Aligned L X F m t p)
    (v : m.Valid) (c : L.Comparable L' A φ)
    (b : Bridge X F m X' F' m A u) :
    Aligned L' X' F' m (u.pullT t) (φ p) := by
  obtain ⟨f,r,a,w,rfl⟩ := b
  exact h.transport v v c f a w

variable [ContinuousConstSMul K.G.Z K.G.Pt]
variable (e : m.Enabled) (d : K.g.OrderRules K.s)
include e d

public lemma Metering.pullLights {P Q : Permission K.G.Z} (f : P ⟶ Q) {t p}
    (h : m.Lights Q t p) :
    m.Lights P (K.H.pullTens f.sub t) (K.G.divPull f p) := by
  have : NeZero P.n := ⟨P.pos.ne'⟩
  have : NeZero Q.n := ⟨Q.pos.ne'⟩
  have := (d.powerOK false true Q).law
  have a : (K.route f.sub).pullV = (K.H.pullLegs f.sub).restrictScalars ℝ :=
    ContinuousLinearMap.ext fun v =>
      (K.route_pullV f.sub v).trans (K.H.pullLegs_apply f.sub v).symm
  rw [Harmonic.pullTens,← a]
  exact h.bridge e.valid (d.powerSub false true f) e.bridge_board

public lemma Metering.singleLights (t p) :
    m.Lights (.single K.G.Z) t p ↔
      Aligned (K.g.yOrders false K.s true) (K.g.board false true _)
        (K.full (K.ord 1)) m t (p.1 0) := by
  have := (d.powerOK false true (.single _)).law
  have := (d.yOK false true).law
  have b := bridge_id (.id _) (K.g.board false true _) (K.full (K.ord 1)) m
  have ord (P : Permission K.G.Z) : IsOrderedModule ℝ (P.Dvs K.G.Pt) := inferInstance
  have := ord (.single _)
  constructor
  · intro h
    rw [← K.id_pullT t]
    exact h.bridge e.valid (d.powerOneSymm false true) b
  · intro h
    rw [← K.id_pullT t,← (Permission.unaryEquiv K.G.Z K.G.Pt).apply_symm_apply p]
    exact h.bridge e.valid (d.powerOne false true) b

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
