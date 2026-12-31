module

public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Seats
public import OAI.NumberTheory.Langlands.LatticeModifications.Multiplex

/-! Interpreting pose comparisons directly at economic covers. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade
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
  {c : Seal.Mode}
  {h : q.SoundWave} {A : Ordnance (q.form h)} {t : q.Table h A} {d : A.ChartBook f}
  {h' : q'.SoundWave} {A' : Ordnance (q'.form h')} {t' : q'.Table h' A'} {d' : A'.ChartBook g}

theorem Hop.reels {J} (e : Hop J q f m q' g m')
    (st : Seat q j f m a) (st' : Seat q' j g m' a') (te : a.lastTempo = a'.lastTempo)
    (M : b.Multiplex border) (c : Seal.Mode) :
    ∃ ψ, Album.Snap.Reels border f g j J a a' c (J.settlement p) ψ :=
  M.reels a a' st.lane st'.lane te e.subset st.palette.slots st'.palette.slots
    (e.runs st.poses st'.poses) c


omit [Serre.Available] in
theorem gate_compare {J : S.Jog} {cmp : A.Call → A'.Call → Prop}
    (links : ∀ z z', J.Rel z z' → cmp (t.call z) (t'.call z')) :
    ∀ u v, (angle j m a t d).compare (angle j m' a' t' d') J u v → cmp u v := by
  rintro _ _ ⟨z,z',h,rfl,rfl⟩
  exact links z z' h

theorem pan_at {J r X Y} (s : Album.Snap.Screening border f g j J a a' c r X Y)
    (st : Seat q j f m a) (st' : Seat q' j g m' a')
    (w : t.Worthy border) (w' : t'.Worthy border)
    (eq : t.book f ((score m).paint f) = d)
    (eq' : t'.book g ((score m').paint g) = d')
    {cmp : A.Call → A'.Call → Prop}
    (links : ∀ z z', J.Rel z z' → cmp (t.call z) (t'.call z')) :
    Matinee.Pan cmp (f.extendTo g) r
      ((angle j m a t d).matinee c X) (fun i => (angle j m' a' t' d').matinee c (Y i)) := by
  refine Matinee.Pan.strengthen ?_ (gate_compare (J := J) (j := j)
    (m := m) (a := a) (d := d) (m' := m') (a' := a') (d' := d') links)
  subst d'
  unfold angle
  rw [← st'.poses.sched]
  exact s.pan (st.active w eq) w' st'.poses.quake

end OAI.NumberTheory.Langlands.LatticeModifications.Parade

