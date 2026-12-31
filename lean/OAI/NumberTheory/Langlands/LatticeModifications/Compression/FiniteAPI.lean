module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Refine
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RayAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActAPI

/-! # API specification: finite compression -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {ι B : Type} [Fintype ι] [AddCommGroup B]
variable {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}

/-- Uniform message modulo periods (relative to a grid).
Includes independence of any sign used in smoothing. -/
def Msg.Uniform (m : Msg ι B M) (K J₀ : ML ι B) : Prop :=
  ∀ z ∈ K, ∃ e : M ≃ M, (∀ v, m.m (e v) - (m.m v + z) ∈ J₀) ∧
    (∀ s, m.smooth = some s → ∀ v, s.bit (e v) = s.bit v)

/-- Input laws at a stage. -/
structure StageLaws (_w : ℝ)
    (m : Msg ι B M) (J : Mark ι B D) (T : ℝ) (x : State H D.lab)
    (s : Stage ι B) : Prop where
  low : LowAll (s.input m J T x) 0
  catalyst : High (catShift s.a.C _ _) (s.input m J T x) T
  ready (full : s.Full m.σ) : Ready s.a.C s.b.noise T (s.input m J T x)
  uniform (h : m.Uniform (grid (s.b.mesh m.σ) B) J.J0) :
    entropy (catPiece ..) (s.input m J T x) = 0

  pad (P : Lab finiteKit) (f : P → G ι B)
      (mem : ∀ p, f p ∈ grid (s.b.mesh m.σ) B) :
    tile id (s.input (m.pad P f) J T x) =
      tile (fun r => ((r.1.1 + s.a.q (f r.2.2), r.1.2), r.2.1)) (s.input m J T x) *
      tile (fun r => r.2.2) (0 : State H P)
  relabel {M' : Lab finiteKit} (e : Lab.Gate M' M) :
    s.input (m.pull e) J T x = push ((Lab.Gate.refl _).prod e.symm) (s.input m J T x)

/-- Signal laws for a covering catalyst. -/
structure CoverLaws {ι B : Type} [AddCommGroup B]
    {D : ALab finiteKit}
    (_K : ML ι B) (a : Catalyst ι B) (J : Mark ι B D) : Prop where
  chart : ∃ (R P : Lab finiteKit)
    (e : Lab.Gate a.C.lab (R.prod (D.lab.prod P))), a.IsChart J e
  signal {R P : Lab finiteKit} {e : Lab.Gate a.C.lab (R.prod (D.lab.prod P))}
    (he : a.IsChart J e)
    {H w} (good : Good H w)
    {T} {x : State H D.lab} (cap : Caps D x 0 T) :
    push e (a.signal J T x) = anchor H R T ⊗ₑ x ⊗ₑ 0
  caps {H w} (good : Good H w)
    {T} {x : State H D.lab} (cap : Caps D x 0 T) :
    Caps a.C (a.signal J T x) 0 T

  precision {D₀ : ALab finiteKit} {J₀ : Mark ι B D₀}
    (valid : J₀.Valid)
    {H w} (good : Good H w)
    {T} {x₀ : State H D₀.lab} {x : State H D.lab}
    (cap : Caps D₀ x₀ 0 T)
    (refine : Refines J J₀ T x x₀) :
    a.Covers _K J₀ ∧ a.signal J T x = a.signal J₀ T x₀

/-- Trials exist; approximation uniform in duration, geometry, rate and
digit state. -/
structure TrialLaws (m : Msg ι B M) (J : Mark ι B D) : Prop where
  full {ε : ℝ} (pos : 0 < ε) :
    ∃ t : Trial ι B M, t.Good m J ε ∧ t.stage.Full m.σ
  uniform {ε : ℝ} (pos : 0 < ε) :
    ∃ δ > 0, ∀ t : Trial ι B M, t.Good m J δ →
    ∀ {H w}, Good H w → ∀ {T} {x : State H D.lab}, Caps D x 0 T →
      dist (extract T (t.input m J T x)) (compress m J T x) ≤ ε * T * √w ∧
      |reduced T (t.input m J T x) - red m J T x| ≤ ε * T * √w ∧
      |deficit T (t.input m J T x) - cost m J T x| ≤ ε * T * w

class FiniteAPI : Prop where
  stages {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
    {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
    {w} {m : Msg ι B M} {J : Mark ι B D} {T} {x : State H D.lab}
    {s : Stage ι B} :
    OK w m J T x → s.Valid m J → StageLaws w m J T x s
  trials {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
    {M : Lab finiteKit} {D : ALab finiteKit} {m : Msg ι B M} {J : Mark ι B D} :
    m.Valid → J.Valid → TrialLaws m J
  covers {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
    {D : ALab finiteKit} {J : Mark ι B D} {a : Catalyst ι B} {K : ML ι B} :
    J.Valid → a.Covers K J → CoverLaws K a J

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
