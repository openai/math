module

public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Vignette
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Passage
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise

/-! Two supplements for Bare:
compare at the two photos under Width passage; self move simplifications.
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade
open _root_.CategoryTheory DG
open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall Supply FieldSetup Scope.Quake Lander Author
open scoped Ac

theorem next_here {I : Type} {S : Theme I} {U : UFrame I} {x : S.Show U}
    {c : Seal.Mode} {F : Face} {m : S.Records} {r : ℝ}
    [BookLaw] [SealLaw]
    (h : x.Admission c F m F m r) (j : IsIso (x.next c F m F m)) :
    x.next c F m F m = 𝟙 _ := by
  rw [← cancel_mono (x.next c F m F m), h.comp h h.admits, Category.id_comp]

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}
  {b : Album x U} {border : Legend.Patch l}

variable {q q' : l.Quake} {m m' : Col → Bool × S.clock.Color}
  {j : ℕ} {f g : Face} {a a' : b.Snap}
  {c : Seal.Mode}
  {h : q.SoundWave} {A : Ordnance (q.form h)} {t : q.Table h A} {d : A.ChartBook f}
  {h' : q'.SoundWave} {A' : Ordnance (q'.form h')} {t' : q'.Table h' A'} {d' : A'.ChartBook g}

theorem pass_here (z : a.Lane f) : Album.Snap.Pass f a a 1 := by
  obtain ⟨_,focus,_⟩ := z.focus
  have v := focus.under.valid
  exact ⟨z,z,le_rfl,
    ⟨a.d.last, v.last_mem focus.under.nonempty, fun _ h => (v.le_last h).1⟩,
    .self _ le_rfl rfl⟩

variable {Jyr : Type} {V : UFrame Jyr} {r : Album.Spool x U V}
  [Serre.Available.{0}]

theorem pan_last {J k ψ} (p0 : r.Passage border f g j J a a' c k ψ)
    {X Y} (s0 : r.Via f g a' c (ψ.obj X) Y)
    (st : Seat q j f m a) (st' : Seat q' j g m' a')
    (w : t.Worthy border) (w' : t'.Worthy border)
    (eq : t.book f ((score m).paint f) = d)
    (eq' : t'.book g ((score m').paint g) = d')
    {cmp : A.Call → A'.Call → Prop}
    (links : ∀ z z', J.Rel z z' → cmp (t.call z) (t'.call z')) :
    Matinee.Pan cmp (f.extendTo g) k
      (r.showing (angle j m a t d) c X) (fun i => r.showing (angle j m' a' t' d') c (Y i)) := by
  refine Matinee.Pan.strengthen ?_ (gate_compare (J := J) (j := j)
    (m := m) (a := a) (d := d) (m' := m') (a' := a') (d' := d') links)
  subst d'
  unfold angle
  rw [← st'.poses.sched]
  exact p0.joint s0 (st.active w eq) w' st'.poses.quake

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
