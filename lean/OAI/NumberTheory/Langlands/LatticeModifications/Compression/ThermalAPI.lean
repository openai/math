module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Calibration
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Limit
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.OK
public import OAI.NumberTheory.Langlands.EN.LowAll

/-!
# API specification: thermals and calibration
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

def Box.logBins {ι : Type} [Fintype ι] (b : Box ι) : ℝ :=
  ∑ i, Real.log (b i).bins.val

/-- Smooth thermal translates. -/
def Box.translate {ι : Type} [Fintype ι] (b : Box ι) (H : Geo finiteKit)
    {M : Lab finiteKit} (s : Smooth ι M) (T : ℝ) (j : ℤ) :=
  push (b.shift s j) (b.state H s T)

/-- Step displacement in blur units. -/
def Scale.step (s : Scale) (j : ℤ) : ℝ := s.η * j

/-- The universal thermal and speed calibration estimates
(`heat:calibration`, `heat:speed`). -/
structure ThermalLaws (C : ℝ) (H : Geo finiteKit) (w : ℝ) : Prop where
  cell (b : Cell) {T} (h : 0 ≤ T) : Caps b.noise (b.thermal H T) 0 T
  box {ι : Type} [Fintype ι] (b : Box ι) {T} (h : 0 ≤ T) :
    Caps b.noise (b.thermal H T) 0 T
  state {ι : Type} [Fintype ι] (b : Box ι) {M : Lab finiteKit}
      (u : Option (Smooth ι M)) {T} (h : 0 ≤ T) :
    LowAll (b.state H u T) 0 ∧ High ((Shift.reg b.noise).onFst M) (b.state H u T) T

  length {ι : Type} [Fintype ι] (b : Box ι) {M : Lab finiteKit}
      (u : Option (Smooth ι M))
      {ε : ℝ} (pos : 0 ≤ ε) (small : ε ≤ 1) (hb : b.Good ε) {T} (h : 0 ≤ T) :
    |lon (b.state H u T) - w * (b.logBins + Fintype.card ι * cLen H w) * T| ≤
      C * dimCost ι * ε ^ (1 / 16 : ℝ) * T * w
  ray {ι : Type} [Fintype ι] (b : Box ι) {M : Lab finiteKit}
      (u : Option (Smooth ι M)) {T} (h : 0 ≤ T) {t} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    b.state H u (t * T) = interp 0 (b.state H u T) t
  calibrated {ι B : Type} [Fintype ι] {M : Lab finiteKit}
      (b : Box ι) (m : Msg ι B M) (hm : m.Valid) (hs : b.Supports m.smooth)
      {ε : ℝ} (pos : 0 ≤ ε) (small : ε ≤ 1) (hb : b.Good ε) {T} (h : 0 ≤ T) :
    |dist (b.state H m.smooth T) 0 ^ 2 - w * (b.logBins + correction H w m) * T^2| ≤
      C * dimCost ι * ε ^ (1 / 16 : ℝ) * T^2 * w
  len_nonpos : cLen H w ≤ 0
  len_lower : -C ≤ cLen H w
  nonpos (u : Option Scale) :
    c2 H w u ≤ 0
  lower (u : Option Scale) :
    -C ≤ c2 H w u
  speed_lower (s : Scale) (h : C ≤ s.d.val) :
    C⁻¹ ≤ speed H w s
  nonneg (s : Scale) :
    0 ≤ speed H w s
  upper (s : Scale) :
    speed H w s ≤ C * s.d.val

  step {ι : Type} [Fintype ι] (b : Box ι) {M : Lab finiteKit}
      (s : Smooth ι M) (fair : s.Fair) (hs : b.Supports (some s))
      {ε : ℝ} (pos : 0 ≤ ε) (small : ε ≤ 1) (hb : b.Good ε) {T} (h : 0 ≤ T)
      (i j : ℤ) :
    let d : ℝ := s.scale.d.val
    let z := |s.scale.step (j - i)|
    |dist (b.translate H s T i) (b.translate H s T j) -
      speed H w s.scale * z * T * √w| ≤
      C * (ε ^ (1 / 16 : ℝ) + d * z) * d * z * T * √w
  step_upper {ι : Type} [Fintype ι] (b : Box ι) {M : Lab finiteKit}
      (s : Smooth ι M) (fair : s.Fair) (hs : b.Supports (some s))
      {ε : ℝ} (pos : 0 ≤ ε) (small : ε ≤ 1) (hb : b.Good ε) {T} (h : 0 ≤ T)
      (i j : ℤ) :
    dist (b.translate H s T i) (b.translate H s T j) ≤
      (speed H w s.scale + C * s.scale.d.val * ε ^ (1 / 16 : ℝ)) *
      |s.scale.step (j - i)| * T * √w
  chord {ι : Type} [Fintype ι] (b : Box ι) {M : Lab finiteKit}
      (s : Smooth ι M) {T} (h : 0 ≤ T)
      (i j k : ℤ) {t : ℝ} (pos : 0 ≤ t) (le : t ≤ 1) (at_k : (k : ℝ) = (1-t)*i + t*j) :
    dist (b.translate H s T k) (interp (b.translate H s T i) (b.translate H s T j) t) ≤
      C * (s.scale.d.val * s.scale.step (j - i))^2 * T * √w

def ThermalLawsAll (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ {H w}, Good H w → ThermalLaws C H w

def thermalC : ℝ := Classical.epsilon ThermalLawsAll

/-- Universal thermal law API. -/
class ThermalAPI : Prop where
  laws : ThermalLawsAll thermalC

lemma one_le_thermalC [ThermalAPI] : 1 ≤ thermalC := ThermalAPI.laws.1

lemma Good.thermal [ThermalAPI] {H w} (h : Good H w) : ThermalLaws thermalC H w :=
  ThermalAPI.laws.2 h

variable {ι B : Type} {M : Lab finiteKit}

open Classical in
def Smooth.offset (s : Smooth ι M) (σ : ι → ℝ) (j : ℤ) (v : M) (i : ι) : ℝ :=
  if i = s.axis then s.sign v * s.scale.step j * σ i else 0

/-- Translate the message by j signed steps. -/
def Msg.step (m : Msg ι B M) (s : Smooth ι M) (j : ℤ) : Msg ι B M where
  σ := m.σ
  smooth := m.smooth
  m v := ((m.m v).1 + s.offset m.σ j v, (m.m v).2)

lemma Msg.Valid.step {m : Msg ι B M} (h : m.Valid) (s : Smooth ι M) (j : ℤ) :
    (m.step s j).Valid := ⟨h.pos, h.fair⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
