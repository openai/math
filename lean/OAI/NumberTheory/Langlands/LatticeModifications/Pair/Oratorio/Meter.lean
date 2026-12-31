module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.WindUp
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Ratios for pairing estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio

open Gauge Filter
open scoped Ac

variable {s t : Format}

/-- Parameters for the cost estimate. -/
structure Bill (s : Format) where
  v : Venue
  x : Player v s
  p : Part x
  e : ℝ
  nn : 0 ≤ e
  a : v.S
  U : x.x.layout.Mask a
  r : Request x.base a
  fits : x.x.Partial U r e
  score : p.run.score (U s.box) ≤ 2 * e

def Bill.error (b : Bill s) : ℝ :=
  |b.p.χ (b.x.C.triCat.unpack b.r.tgt) - len _ (b.p.run.p.after (b.U s.box)).quot|


/-- Parameters for the output estimate. -/
structure Tape (s t : Format) where
  v : Venue
  x : Player v s
  y : Player v t
  q : Part y
  d : Pad x.x y.x
  e : ℝ
  duplex : d.Duplex e
  right : d.swap.Tracks q.run e
  r : d.Req
  fits : d.Partial r e

abbrev Tape.listen (b : Tape s t) :=
  b.d.listen b.r b.q.run b.q.sound

lemma Tape.nn (b : Tape s t) : 0 ≤ b.e := b.duplex.nonneg


/-- Additional parameters for playback. -/
structure Stereo (s t : Format) extends Tape s t where
  p : Part x
  left : d.Tracks p.run e

def Stereo.error (b : Stereo s t) : ℝ :=
  |b.p.χ b.listen - b.d.read b.p.run b.q.run|


/-- Copies estimate parameters. -/
structure Echo (s t : Format) where
  v : Venue
  x : Player v s
  y : Player v t
  p : Part x
  q : Part y
  d : Pad x.x y.x
  e : ℝ
  duplex : d.Duplex e
  left : d.Tracks p.run e
  right : d.swap.Tracks q.run e
  d' : Pad x.x y.x
  e' : ℝ
  duplex' : d'.Duplex e'
  left' : d'.Tracks p.run e'
  right' : d'.swap.Tracks q.run e'
  copies : d.Copies d' (e+e')

def Echo.error (b : Echo s t) : ℝ :=
  |b.d.read b.p.run b.q.run - b.d'.read b.p.run b.q.run|


variable [Serre.Available.{0}] [ScopeAPI]

namespace Tape

variable (g : Gauge ℕ) (b : ℕ → Tape s t)

abbrev X := Orchestra.gather g (fun i => (b i).x)

abbrev Y := Orchestra.gather g (fun i => (b i).y)

abbrev Q : Symphony (Y g b) := ⟨fun i => (b i).q⟩

abbrev song (h : g.bar (fun i => (b i).e) = 0) : Song (X g b) (Y g b) :=
  ⟨_,_,fun i => (b i).duplex,h⟩

abbrev run (h : g.bar (fun i => (b i).e) = 0) :
    WindUp (song g b h) (Q g b) :=
  ⟨_,fun i => (b i).fits,fun i => (b i).right⟩

end Tape


variable [BUP.Law]

theorem bill (s : Format) :
    ∀ᶠ M in atTop, ∀ b : Bill s, b.error ≤ M * b.e := by
  refine ratio _ _ Bill.nn ?_
  intro g b h
  let x := Orchestra.gather g (fun i => (b i).x)
  let p : Symphony x := ⟨fun i => (b i).p⟩
  exact (p.cost (a := Ac.piObj fun i => (b i).a)
    _ _ (fun i => (b i).fits) (fun i => (b i).score) h).le

theorem stereo (s t : Format) :
    ∀ᶠ M in atTop, ∀ b : Stereo s t, b.error ≤ M * b.e := by
  refine ratio _ _ (fun b => b.nn) ?_
  intro g b h
  let a i := (b i).toTape
  let p : Symphony (Tape.X g a) := ⟨fun i => (b i).p⟩
  exact ((Tape.run g a h).playback (p := p) (fun i => (b i).left)).le

theorem echo (s t : Format) :
    ∀ᶠ M in atTop, ∀ b : Echo s t, b.error ≤ M * (b.e + b.e') := by
  refine ratio _ _ (fun b => add_nonneg b.duplex.nonneg b.duplex'.nonneg) ?_
  intro g b h
  rw [bar_add] at h
  obtain ⟨a,a'⟩ := (add_eq_zero_iff_of_nonneg
    (g.nonneg fun i => (b i).duplex.nonneg) (g.nonneg fun i => (b i).duplex'.nonneg)).mp h
  let x := Orchestra.gather g (fun i => (b i).x)
  let y := Orchestra.gather g (fun i => (b i).y)
  let p : Symphony x := ⟨fun i => (b i).p⟩
  let q : Symphony y := ⟨fun i => (b i).q⟩
  let d : Song x y := ⟨_,_,fun i => (b i).duplex,a⟩
  let d' : Song x y := ⟨_,_,fun i => (b i).duplex',a'⟩
  exact (d.copies d' (p := p) (q := q) (fun i => (b i).left) (fun i => (b i).right)
    (fun i => (b i).left') (fun i => (b i).right') (fun i => (b i).copies)).le

section

variable {C : TriCat.{0}} (P : Price C) {X Y : C.ac} (f : Mor X Y)

def loss : ℝ :=
  P.mass (P.upper (1/8) (low P f)) +
    P.mass (P.lower (7/8) (P.upper (1/2) (C.coneObj f.untri)))

omit [Serre.Available.{0}] [ScopeAPI] [BUP.Law] in
lemma loss_nn : 0 ≤ loss P f := add_nonneg (P.mass_nonneg _) (P.mass_nonneg _)

omit [Serre.Available.{0}] [ScopeAPI] [BUP.Law] in
lemma loss_gap {e} (h : loss P f ≤ e) : Gap P f e :=
  ⟨(le_add_of_nonneg_right (P.mass_nonneg _)).trans h,
    (le_add_of_nonneg_left (P.mass_nonneg _)).trans h⟩

end


/-- Sensor estimate parameters. -/
structure Receiver (s t : Format) extends Tape s t where
  χ : x.C.triCat → ℝ
  charge : IsCharge χ
  bound (T) : |χ T| ≤ x.x.price.mass T
  z : Request x.base (q.run.p.wire ⊗ₒ d.reg)
  sensor : d.Sensor q.run.p z e

namespace Receiver

variable (b : Receiver s t)

abbrev arrow := b.x.x.seed.composite b.q.run.p b.z.arrow

def err : ℝ := |b.χ b.listen - b.d.sensor b.q.run.p b.z b.χ|

def total : ℝ :=
  loss b.x.x.price b.z.arrow + loss b.x.x.price b.arrow + b.err

omit [Serre.Available.{0}] [ScopeAPI] [BUP.Law] in
lemma read {e} (h : b.total ≤ e) :
    Gap b.x.x.price b.z.arrow e ∧ Gap b.x.x.price b.arrow e ∧ b.err ≤ e := by
  unfold total at h
  have he : 0 ≤ b.err := abs_nonneg _
  have l := loss_nn b.x.x.price b.z.arrow
  have r := loss_nn b.x.x.price b.arrow
  exact ⟨loss_gap _ _ (by linarith),loss_gap _ _ (by linarith),by linarith⟩

end Receiver

theorem receiver (s t : Format) :
    ∀ᶠ M in atTop, ∀ b : Receiver s t, b.total ≤ M * b.e := by
  refine ratio _ _ (fun b => b.nn) ?_
  intro g b h
  let a i := (b i).toTape
  let x := Tape.X g a
  let q := Tape.Q g a
  let d := Tape.song g a h
  let z : Key x (q.prog.wire ⊗ₒ d.reg) :=
    highKey (fun i => (b i).z) (fun i => (b i).sensor.pos)
  have bd : Bound x.P (fun i => (b i).χ) 1 :=
    ⟨fun i => (b i).charge,fun i X => by rw [one_mul]; exact (b i).bound X⟩
  obtain ⟨l,r,e⟩ := (Tape.run g a h).sensor z (fun i => (b i).sensor) bd
  unfold Receiver.total loss
  rw [bar_add,bar_add,bar_add,bar_add]
  have plus {v w : g.K} (p : v = 0) (q : w = 0) : v+w = 0 := by rw [p,q,add_zero]
  exact (plus (plus (plus l.1 l.2) (plus r.1 r.2)) e).le

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio
