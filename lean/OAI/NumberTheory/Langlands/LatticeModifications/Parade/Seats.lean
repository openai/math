module

public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Square
public import OAI.NumberTheory.Langlands.LatticeModifications.Banquet
public import OAI.NumberTheory.Langlands.LatticeModifications.Airline

/-!
# Seats

Pose issuance by arithmetic Era. Available Poses; any seats witness the
settings. In particular from any chamber or joint palette to larger ones
across poses: invoke `Airworthy.flies`, using `Hop.runs`. And the analytics
of Pan joints ([C-R], [C-T]), likewise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade
open Supply FieldSetup Scope.Quake

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
open Lander Author
open scoped Ac

variable {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}
  {b : Album x U} {border : Legend.Patch l}

/-- A seat for these settings. -/
structure Seat (q : l.Quake) (j : ℕ) (f : Face) (m : Col → Bool × S.clock.Color)
    (a : b.Snap) : Prop where
  palette : Mixed q j f m
  poses : Poses q j m a.t
  lane : a.Lane f

variable {q : l.Quake} {m : Col → Bool × S.clock.Color} {j : ℕ} {f : Face} {a : b.Snap}

theorem Mixed.seated [Serre.Available.{0}] (pa : Mixed q j f m) (h : Ideal q)
    (air : b.Airworthy border) {w : Tempo U} (vw : w.Valid) :
    ∃ a : b.Snap, Seat q j f m a ∧ a.lastTempo = w := by
  obtain ⟨_, t, pose⟩ := poses q j m
  obtain ⟨a, e, la, tempo⟩ := air.seats t w pa.nonempty (pa.fits h pose) vw
  refine ⟨a, ⟨pa, ?_, la⟩, tempo⟩
  change Poses q j m a.sight.2
  rw [e]
  exact pose

variable {h : q.SoundWave} {A : Wall.Ordnance (q.form h)} {t : q.Table h A}

variable {d : A.ChartBook f}

/-- Use earnings at any such book. Chambers: by Worthy.chamber, at A.alcove. -/
abbrev angle (j : ℕ) (m : Col → Bool × S.clock.Color)
    (a : b.Snap) (t : q.Table h A) (d : A.ChartBook f) :=
  a.angle j (t.stage f ((score m).paint f) d)

theorem Seat.stage (st : Seat q j f m a)
    (eq : t.book f ((score m).paint f) = d) :
    t.stage f ((score m).paint f) d = t.joint f (a.t.sched.paint f) := by
  rw [st.poses.sched, ← eq]

theorem Seat.active (st : Seat q j f m a) (w : t.Worthy border)
    (eq : t.book f ((score m).paint f) = d) :
    (t.stage f ((score m).paint f) d).Active border a.t j := by
  rw [st.stage eq]
  exact w.active st.palette.slots st.lane.fits.legal st.poses.quake

theorem Seat.admitted (st : Seat q j f m a) (w : t.Worthy border)
    (eq : t.book f ((score m).paint f) = d) :
    (angle j m a t d).Admitted border :=
  st.lane.admitted (st.active w eq)

theorem Seat.as_pose (st : Seat q j f m a)
    (eq : t.book f ((score m).paint f) = d) :
    angle j m a t d = ⟨j,f,_,t.joint f (a.t.sched.paint f)⟩ := by
  unfold angle
  rw [st.stage eq]

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
