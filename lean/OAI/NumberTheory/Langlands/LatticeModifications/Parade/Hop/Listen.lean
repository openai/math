module

public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Seats
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Radio

/-!
# Hear at hop

Take two poses to compare by a leg.
We get the `Hear` credential for that leg,
for use in refinancing.
This is a companion checkpoint to Vignette's
`Hop.reels` and `pan_at`: in particular
parameterized by the same hop and economic books.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade

open CategoryTheory.Langlands
open Supply FieldSetup Scope.Quake
open Lander Author
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}
  {b : Album x U} {border : Legend.Patch l}
  [Serre.Available.{0}]

open Wall
variable {q q' : l.Quake} {m m' : Col → Bool × S.clock.Color}
  {j : ℕ} {f g : Face} {a a' : b.Snap}
  {h : q.SoundWave} {A : Ordnance (q.form h)} {t : q.Table h A} {d : A.ChartBook f}
  {h' : q'.SoundWave} {A' : Ordnance (q'.form h')} {t' : q'.Table h' A'} {d' : A'.ChartBook g}

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Teller

theorem Hop.hear_at
    [U.CI] [LocalCore C] [SemTensor C] [TailTensor C] [PrintLaw]
    [Deposit.TowerLaw] [Berth.HangarLaw] [BookLaw] [SealLaw] [Price.InitialAPI]
    [Deposit.RoundTrip] [MintLaw]
    (enl : b.Enlisted border) (skies : P.ClearSkies)
    {J} (e : Hop J q f m q' g m')
    (st : Seat q j f m a) (st' : Seat q' j g m' a') (te : a.lastTempo = a'.lastTempo)
    (w : t.Worthy border) (w' : t'.Worthy border)
    (eq : t.book f ((score m).paint f) = d)
    (eq' : t'.book g ((score m').paint g) = d')
    {cmp : A.Call → A'.Call → Prop}
    (links : ∀ z z', J.Rel z z' → cmp (t.call z) (t'.call z'))
    {X Y} {hx : d.shelf.Active X} {hy : d'.shelf.Active Y}
    (k : (d.quote X hx).Leg (d'.quote Y hy) cmp (f.extendTo g)) :
    ((angle j m a t d).deposit X).Hear ((angle j m' a' t' d').deposit Y)
      b.run.buttons (fun _ => S.clock.totalDim) k.map (J.settlement p) := by
  have jog := e.runs st.poses st'.poses
  have lf := st'.lane.mono e.subset st.lane.nonempty
  have cross := skies.crosses (U := U) enl.warm st.lane.fits lf.fits st.palette.slots jog
  revert hy
  subst d'
  unfold angle
  rw [← st'.poses.sched]
  intro hy k
  let u : (d.quote X hx).Leg ((a'.joint j g t').stage.book.quote Y hy)
      ((a.angle j (t.stage f ((score m).paint f) d)).compare (a'.joint j g t') J)
      (f.extendTo g) :=
    {k with run := fun hc hd v => k.run hc hd (by
      obtain ⟨z,z',j,rfl,rfl⟩ := v
      exact links z z' j)}
  exact enl.radio_joint st.lane st'.lane te e.subset st.palette.slots st'.palette.slots
    cross jog (st.active w eq) w' st'.poses.quake u

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
