module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Mark
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Lift
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Payload
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Station

/-!
# Sheet charts at archimedean places (paper 1 §§L, B)

A sheeted problem in its raw frame. The only analytic control asked is
pathwise analyticity, or (for use with varying sheets) also moderate growth
with fixed exponent. No reference to a particular finite cover here.

This file includes the convention for building a raw station from measurement
data and cusp idempotent matrices, over any base field containing ℚ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves Matrix Path.Homotopic.Quotient
open scoped Kronecker

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]

/-- Station from measurement data and matrices for reading a label.
`q=0` for unrounded; otherwise rounded to the q-grid. -/
def Core.station (C : Core T F) {n : ℕ} [NeZero n] {K Sh : Type} [CommRing K]
    [Algebra ℚ K] (D : ZMod n → Matrix Sh Sh (PowerSeries K)) (q : ℕ) :
    Station T F Sh (ZMod n) (PowerSeries K) where
  rd i := PowerSeries.map (algebraMap ℚ K) (C.rd i)
  wd i := PowerSeries.map (algebraMap ℚ K) (C.wd i)
  lbl r := PowerSeries.C (algebraMap ℚ K (pick q (QZ.ofZMod n r)))
  D := D

lemma Core.station_change (C : Core T F) {n : ℕ} [NeZero n] {K L Sh : Type}
    [CommRing K] [CommRing L] [Algebra ℚ K] [Algebra ℚ L]
    (D : ZMod n → Matrix Sh Sh (PowerSeries K)) (q : ℕ) (f : K →+* L) :
    (C.station D q).change f =
      C.station (fun r => (D r).map (PowerSeries.map f)) q := by
  have hf (x : ℚ) : f (algebraMap ℚ K x) = algebraMap ℚ L x :=
    DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ K)) (algebraMap ℚ L)) x
  ext <;> simp [station, Station.change, PowerSeries.coeff_map, hf]

/-- Sheet chart data. -/
structure Charts (C : Core T F) (n : ℕ) (Sh : Type) [Fintype Sh] [DecidableEq Sh] where
  label : Sh → F ⊕ T → ZMod n
  move : C.Loop → Equiv.Perm Sh
  /-- Global/raw → sheet, along a path. -/
  chart : {x : C.plane} → πpath C.anchor x → GL Sh ℂ
  /-- Idempotent matrices in raw coordinates. -/
  D : ZMod n → Matrix Sh Sh (PowerSeries ℂ)

namespace Charts

variable {C : Core T F} {n : ℕ} {Sh : Type} [Fintype Sh] [DecidableEq Sh]
  (X : Charts C n Sh)

/-- Top label at this level. -/
def top (s : Sh) : T → ZMod n := X.label s ∘ Sum.inr

/-- Reader value on the label. -/
def residue (s : Sh) : ZMod n := C.readMod (X.label s)

/-- Idempotent matrix in sheet coordinates. -/
def projector (r : ZMod n) : Matrix Sh Sh ℂ :=
  diagonal (fun s => if X.residue s = r then 1 else 0)

/-- Idempotent matrix along a path. -/
def along {x : C.plane} (p : πpath C.anchor x) (r : ZMod n) : Matrix Sh Sh ℂ :=
  (X.chart p)⁻¹.val * X.projector r * (X.chart p).val

/-- Compatibility of sheet charts, labels and cusp expansions. -/
structure Valid : Prop where
  mon (p : C.Loop) (s : Sh) : X.label (X.move p s) = (C.Mn n p).val *ᵥ X.label s
  trans (p : C.Loop) {x} (q : πpath C.anchor x) (s i) :
    (X.chart (p.trans q)).val s i = (X.chart q).val (X.move p s) i
  analytic {x} (p : πpath C.anchor x) (s i) :
    AnalyticAt ℂ (fun y => (X.chart (p.trans (direct x (toU _ y)))).val s i) (x : ℂ)
  cusp (r : ZMod n) : ∃ δ : ℝ, 0 < δ ∧ ∀ (x : C.plane), ‖(x:ℂ)‖ < δ →
    ∀ p : Path C.anchor x, C.InCusp p → ∀ i j,
      HasSum (fun k => PowerSeries.coeff k (X.D r i j) * (x:ℂ)^k)
        (X.along (Path.Homotopic.Quotient.mk p) r i j)

def meter (x : C.plane) : GL Sh ℂ :=
  X.chart (direct C.anchor x)

/-- Additional growth hypothesis used with varying sheets. -/
def Tame (d : ℕ) : Prop :=
  ∃ c : ℝ, ∀ x : C.plane, BothLE
    (c * (max 1 ‖(x:ℂ)‖)^d / ‖C.line.d.eval₂ (algebraMap ℚ ℂ) x‖) (X.meter x)

/-- Physical coordinates: pointwise sheet evaluations, keeping all other
variables in their raw frame. -/
def phys (d : ℕ) : Meters C.toBase (St F Sh d) :=
  fun _ x => (X.meter x).kronecker 1

variable [NeZero n] (q : ℕ) (z : T → ℂ) (sc : Script T F)
  (a : ℕ → ℂ) (d : ℕ) (t : Tape ℂ) (m : ℕ)

abbrev stat := C.station X.D q

/-- Gate in raw coordinates. -/
def raw : ScriptMat T F Sh d m sc.len ℂ :=
  (X.stat q).gate z sc a d t m

/-- Gate in physical coordinates. -/
def physical : ScriptMat T F Sh d m sc.len ℂ :=
  t.view m sc.len (X.phys d) ((X.stat q).program z sc a d)

lemma physical_eq :
    X.physical q z sc a d t m =
      warped (intoJet m (X.phys d sc.len)) (X.raw q z sc a d t m)
        (fromJet m (X.phys d 0)) := rfl

end Charts
end OAI.NumberTheory.Transcendence.MumfordTate.L
