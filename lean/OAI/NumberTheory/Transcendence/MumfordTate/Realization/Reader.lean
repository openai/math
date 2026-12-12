module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Natural
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Sys
public import OAI.NumberTheory.Transcendence.Groups.RSys.Readable
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-!
# Reading realizations from gauges

Slots and period jumps of any natural realization rule define gauges.
Hence there is a reader which, on all framed cells over a field, reads
the systems from the gauge systems.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate
open Groups Cell

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {k : Type} [Field k] (s : k →+* ℂ)

/-- The gauge defined by these operators, with fallback. -/
def FrameOp.gauge (w : FrameOp) : Gauge s :=
  Classical.epsilon fun g =>
    ∀ {X : Cell (SchFT k)} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
      (r : X.Frames s i n), g.gl X i r.b = w.mat r

/-- Gauge defined by complex period jumps. -/
def jumpGauge (σ : GalC) : Gauge s := (FrameOp.jump σ).gauge s

namespace FrameRule

variable (R : FrameRule K I)

/-- Read generators from gauges. -/
def reader (a : RSys.Gen K I) : Gauge s :=
  (R.gen a).gauge s

lemma reader_inl (a) : R.reader s (.inl a) = (R.slot a).gauge s := rfl

lemma reader_inr (σ) : R.reader s (.inr σ) = jumpGauge s σ.1 := rfl

namespace Natural

variable [Frames.Existence]
variable {s R} (hR : R.Natural)
include hR
variable {X : Cell (SchFT k)} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]

lemma gl_reader (hs : LandsIn s K) (a : RSys.Gen K I) (r : X.Frames s i n) :
    (R.reader s a).gl X i r.b = (R.obj r).gen a := by
  let c : Gauge.Coords s :=
    { Frame := fun X i m => X.Frames s i m
      exists_frame := fun X i => ⟨.of _, ⟨X.frames s i⟩⟩
      b := Frames.b
      mat := fun x => (R.obj x).gen a
      pull := fun f x y => (hR.pull hs f x y).gen_comm a
      shift := fun h x y => (hR.shift hs h x y).gen_comm a
      cross := fun h x y z => by
        simpa only [RSys.tens_gen, glTens_val] using (hR.cross hs h x y z).gen_comm a }
  have hex : ∃ g : Gauge s, ∀ {X : Cell (SchFT k)} {i : ℤ} {n : Type}
      [DecidableEq n] [Fintype n] (r : X.Frames s i n),
      g.gl X i r.b = (R.gen a).mat r :=
    ⟨c.gauge, fun {_ _ n} _ _ x => (c.gl_gauge (m := .of n) x).trans (R.obj_gen x _)⟩
  rw [obj_gen]
  exact Classical.epsilon_spec hex r
lemma reads (hs : LandsIn s K) (r : X.Frames s i n) :
    RSys.Reads (R.reader s) (X.gsys s i r.b) (R.obj r) where
  read a := hR.gl_reader hs a r

lemma slot (hs : LandsIn s K) (a : I) (r : X.Frames s i n) :
    ((R.slot a).gauge s).gl X i r.b = (R.obj r).T a :=
  hR.gl_reader hs (.inl a) r

lemma jump (hs : LandsIn s K) {σ : GalC} (hσ : Fixes σ K) (r : X.Frames s i n) :
    (jumpGauge s σ).gl X i r.b = (R.obj r).jump σ :=
  hR.gl_reader hs (.inr ⟨σ,hσ⟩) r

theorem readable :
    R.Geometric ≤ (IsNori (algebraMap ℚ ℂ)).Readable (R.reader (algebraMap ℚ ℂ)) := by
  refine RSys.Pred.generate_le ?_ ((tensorClosed_isNori _).readable _)
  rintro n _ _ _ ⟨X,i,r,rfl⟩
  exact RSys.Pred.readable_of_reads (hR.reads .rat r) (isNori_gsys ..)

end Natural
end FrameRule
end OAI.NumberTheory.Transcendence.MumfordTate
