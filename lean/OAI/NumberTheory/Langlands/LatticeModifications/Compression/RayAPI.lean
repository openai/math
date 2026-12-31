module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalAPI

/-!
# API specification: calibration, rays and pairs

Real compression, Paper 4 `comp:cal`, `comp:change`, `comp:ray`, `comp:pair`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Filter Topology

variable {ι B : Type} [Fintype ι] [AddCommGroup B]
variable {M : Lab finiteKit} {D : ALab finiteKit}
variable {H : Geo finiteKit}

/-- Calibrated absolute length. -/
def calLen (w : ℝ) (m : Msg ι B M) (J : Mark ι B D) (T : ℝ) (x : State H D.lab) : ℝ :=
  backLen H w m J.J * T * w + lon x

/-- Per-unit-rate calibration constant (`comp:pair`). -/
def cal (H : Geo finiteKit) (w : ℝ) (m : Msg ι B M) (J : Mark ι B D) : ℝ :=
  volumeTerm m J.J + correction H w m

/-- Calibrated absolute squared norm. -/
def calSq (w : ℝ) (m : Msg ι B M) (J : Mark ι B D) (T : ℝ) (x : State H D.lab) : ℝ :=
  cal H w m J * T^2 * w + dist x 0 ^ 2

/-- Calibrated absolute squared distance. -/
def calPair (w : ℝ) (m : Msg ι B M) (J : Mark ι B D)
    (S : ℝ) (x : State H D.lab) (T : ℝ) (y : State H D.lab) : ℝ :=
  cal H w m J * (T - S)^2 * w + dist x y ^ 2

/-- Laws at any valid datum, no activation assumption. -/
structure CalLaws (w : ℝ) (m : Msg ι B M) (J : Mark ι B D) (T : ℝ)
    (x : State H D.lab) : Prop where
  converges : Tendsto (fun t => deficit T (Trial.input t m J T x)) (trials m J)
    (𝓝 (cost m J T x))
  nonneg : 0 ≤ cost m J T x
  red_nonneg : 0 ≤ red m J T x
  reduced : red m J T x ^ 2 =
    calSq w m J T x - T * calLen w m J T x + T^2 * rate H M / 4 + T * cost m J T x
  lower : LowAll (compress m J T x) 0
  length : |lon (compress m J T x) - calLen w m J T x| ≤ 4 * cost m J T x
  zero : T = 0 → x = 0 ∧ compress m J T x = 0 ∧ cost m J T x = 0

/-- Error scale in the pair estimate. If midpoint cost ≤ T*w*ε,
take this factor times T*√w. -/
def pairFactor (M : Lab finiteKit) (ε : ℝ) : ℝ :=
  √(ε + √(ε * Real.log (Nat.card M)))

/-- Estimates along chords at variable durations, with C universal. -/
structure PairLaws (C w : ℝ) (m : Msg ι B M) (J : Mark ι B D)
    (S : ℝ) (x : State H D.lab) (T : ℝ) (y : State H D.lab) : Prop where
  interp_ok {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) :
    OK w m J ((1-t)*S + t*T) (interp x y t)

  concave {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) :
    (1-t)*cost m J S x + t*cost m J T y ≤
      cost m J ((1-t)*S + t*T) (interp x y t)
  chord {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) :
    let u := (1-t)*S + t*T
    let z := interp x y t
    dist (compress m J u z) (interp (compress m J S x) (compress m J T y) t) ≤
      C * √(u * cost m J u z)
  pair {U : ℝ} (hs : S ≤ U) (ht : T ≤ U)
      {ε : ℝ} (he : 0 ≤ ε)
      (hc : cost m J ((S+T)/2) (interp x y (1/2)) ≤ ε * U * w) :
    let E := C * pairFactor M ε * U * √w
    let d := calPair w m J S x T y
    (-(E^2)) ≤ d ∧
    |dist (compress m J S x) (compress m J T y) - √d| ≤ E

def PairLawsAll (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
    {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
    {w : ℝ} {m : Msg ι B M} {J : Mark ι B D} {S : ℝ} {x : State H D.lab}
    {T : ℝ} {y : State H D.lab},
    OK w m J S x → OK w m J T y → PairLaws C w m J S x T y

def pairC : ℝ := Classical.epsilon PairLawsAll

/-- Rays and calibration API. -/
class RayAPI : Prop where
  calibration {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
    {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
    {w : ℝ} {m : Msg ι B M} {J : Mark ι B D} {T : ℝ} {x : State H D.lab} :
    OK w m J T x → CalLaws w m J T x
  pairs : PairLawsAll pairC

variable [RayAPI] [Finite B] {w : ℝ} {m : Msg ι B M} {J : Mark ι B D}

lemma one_le_pairC : 1 ≤ pairC := RayAPI.pairs.1

lemma OK.calib {T : ℝ} {x : State H D.lab}
    (h : OK w m J T x) : CalLaws w m J T x :=
  RayAPI.calibration h

lemma OK.pairs {S T : ℝ} {x y : State H D.lab}
    (h : OK w m J S x) (h' : OK w m J T y) :
    PairLaws pairC w m J S x T y :=
  RayAPI.pairs.2 h h'

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
