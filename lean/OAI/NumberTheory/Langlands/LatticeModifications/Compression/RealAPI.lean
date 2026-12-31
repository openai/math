module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Observe
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Refine
public import OAI.NumberTheory.Langlands.FinLaw.EntropyDefs

/-!
# API specification: real stability estimates

Primary statements for Paper 4 `comp:real` and `comp:grid` (and applications in
Paper 5, `pulse:row`). This module is the interface, not the proofs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Filter Topology

/-- Laws at a single valid datum. C is an absolute constant.
`Z` a complete metric space; `P` satisfies `IsProbe`. -/
structure RealLaws (C : ℝ)
    {ι B : Type} [Fintype ι] [AddCommGroup B]
    {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
    {Z : Type} [MetricSpace Z] [Nonempty Z]
    (w : ℝ) (m : Msg ι B M) (J : Mark ι B D) (T : ℝ) (x : State H D.lab)
    (P : Readout H M Z) : Prop where
  converges : Tendsto (fun t => P (Trial.input t m J T x)) (trials m J)
    (𝓝 (observe P m J T x))
  /-- If already on grid. -/
  stage {s : Stage ι B} (hs : s.Valid m J) {ε : ℝ} (pos : 0 ≤ ε) (small : ε ≤ 1)
      (hb : s.b.Good ε) :
    dist (observe P m J T x) (P (s.input m J T x)) ≤
      C * dimCost ι * ε ^ (1 / 16 : ℝ) * T * √w
  trial {t : Trial ι B M} {ε : ℝ} (pos : 0 ≤ ε) (small : ε ≤ 1/2)
      (ht : t.Good m J ε) :
    dist (observe P m J T x) (P (t.input m J T x)) ≤
      C * dimCost ι * ε ^ (1 / 16 : ℝ) * T * √w
  digit {y} (hy : Caps D y 0 T) :
    dist (observe P m J T x) (observe P m J T y) ≤ dist x y
  message (m' : Msg ι B M) (σ : m'.σ = m.σ) (u : m'.smooth = m.smooth)
      (tag : ∀ v, (m'.m v).2 = (m.m v).2)
      {h : ℝ} (mean : (FinLaw.unif M).expect
        (fun v => ‖scaled m.σ ((m'.m v).1 - (m.m v).1)‖) ≤ h) :
    dist (observe P m J T x) (observe P m' J T x) ≤
      C * dimCost ι * h ^ (1 / 3 : ℝ) * T * √w
  entropy (m' : Msg ι B M) (σ : m'.σ = m.σ) (u : m'.smooth = m.smooth) :
    dist (observe P m J T x) (observe P m' J T x) ≤
      C * √((FinLaw.unif M).entropy (fun v => m'.m v - m.m v)) * T * √w
  transport (L : V ι ≃ₗ[ℝ] V ι) {B' : Type} [AddCommGroup B'] (e : B ≃+ B')
      {ε : ℝ} (pos : 0 ≤ ε) (small : ε ≤ 1/2) (near : NearId m.σ L ε) :
    dist (observe P m J T x) (observe P (m.push L e) (J.push L e) T x) ≤
      C * dimCost ι * ε ^ (1 / 16 : ℝ) * T * √w
  precision {D' : ALab finiteKit} {J' : Mark ι B D'} {x' : State H D'.lab}
      (valid : J'.Valid) (refine : Refines J' J T x' x) :
    observe P m J' T x' = observe P m J T x
  unsmooth :
    dist (observe P m J T x) (observe P {m with smooth := none} J T x) ≤ C * T * √w
  step {s} (hs : m.smooth = some s) (i j : ℤ) :
    dist (observe P (m.step s i) J T x) (observe P (m.step s j) J T x) ≤
      speed H w s.scale * |s.scale.step (j - i)| * T * √w

def RealLawsAll (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
    {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
    {Z : Type} [MetricSpace Z] [Nonempty Z] [CompleteSpace Z]
    {w : ℝ} {m : Msg ι B M} {J : Mark ι B D} {T : ℝ} {x : State H D.lab}
    {P : Readout H M Z},
    OK w m J T x → IsProbe H T M P → RealLaws C w m J T x P

/-- The universal constant for the real stability estimates. -/
def realC : ℝ := Classical.epsilon RealLawsAll

/-- Real stability estimates for any compatible readout. -/
class RealAPI : Prop where
  laws : RealLawsAll realC

variable [RealAPI]

lemma one_le_realC : 1 ≤ realC := RealAPI.laws.1

lemma OK.real
    {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
    {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
    {Z : Type} [MetricSpace Z] [Nonempty Z] [CompleteSpace Z]
    {w : ℝ} {m : Msg ι B M} {J : Mark ι B D} {T : ℝ} {x : State H D.lab}
    (h : OK w m J T x)

    (P : Probe H T M Z) :
    RealLaws realC w m J T x P.read :=
  RealAPI.laws.2 h ⟨P, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
