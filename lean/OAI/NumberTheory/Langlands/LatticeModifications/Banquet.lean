module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSunray
public import OAI.NumberTheory.Langlands.LatticeModifications.Forecourt
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting

/-!
A menu of economic interpretation stages.

A **table** is for a neutral unary quake and ordnance. It gives a
province concerning that quake, and defines stages with price readings
on this province. The stages are set up on arbitrary palettes (faces of
colours with paint). We give the table's worthiness condition:
these stages activate whenever the palette is suitable, and on an
ordinary quake the stages are the ordinary chamber stages. The condition
also includes palette compatibility of the chart prices (“same pigment
same price”), crucial for enlarging palettes horizontally.

A **sunset** fixes the ordnance plan. We consider banquets (tables
for each quake), and specify on which quakes the tables are worthy.
For comparison at a wall, we also require a very useful pointwise
identity: at the left crop, we have agreement even literally on the
Calls, on corresponding strings and labels.

The point of all this is to state laws of horizontal wages at such a
banquet. We can also use individual tables or stages elsewhere, without
the plan. All the definitions here form merely a low interface, giving
no existence or comparison law.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

open AG Supply

variable {l : S.Scope p}

namespace FieldSetup.Scope.Quake

structure Table (q : l.Quake) (h : q.SoundWave) (A : Ordnance (q.form h)) where
  P : Province l
  fee (X : A.Rig) : VDivR X.farm.param →ₗ[ℝ] P.O.Fee
  call : q.Pair → A.Call
  book (f : Face) (paint : (f → ℝ) →ₗ[ℝ] S.clock.Pigment → ℝ) : A.ChartBook f

namespace Table

variable {q : l.Quake} {h : q.SoundWave} {A : Ordnance (q.form h)}
  (t : q.Table h A)

abbrev forecourt : Forecourt l where
  q := q
  form := q.form h
  A := A
  P := t.P
  call := t.call

section
variable (f : Face) (paint : (f → ℝ) →ₗ[ℝ] S.clock.Pigment → ℝ)

abbrev stage (b : A.ChartBook f) : t.forecourt.Stage f where
  book := b
  price X := {
    pigment := paint
    read := t.fee X
    depth := A.depth
  }

abbrev joint := t.stage f paint (t.book f paint)

abbrev plain := t.stage f paint (A.alcove (q.dial h f paint))

end

structure Worthy (R : Legend.Patch l) : Prop where
  sound : t.forecourt.Sound R
  casts {f : Face} {paint} : f.Nonempty → q.Brackets f paint → (t.joint f paint).Casts
  chamber : q.shape.Ordinary → ∀ f paint,
    t.book f paint = A.alcove (q.dial h f paint)
  ok (f paint g paint') : (t.book f paint).ok = (t.book g paint').ok
  price (f : Face) (paint : (f → ℝ) →ₗ[ℝ] S.clock.Pigment → ℝ)
    (g : Face) (paint' : (g → ℝ) →ₗ[ℝ] S.clock.Pigment → ℝ) (X x y) :
    paint x = paint' y →
    (t.book f paint).price X x = (t.book g paint').price X y

variable {R : Legend.Patch l} {y : ℕ → S.QuakeShape} {a : Terrain l y}
  {f : Face} {j : ℕ}

lemma brackets (hs : f.slots = {j}) (ha : a.Legal f)
    (he : a.venue.quake j = q) :
    q.Brackets f (a.sched.paint f) := by
  subst q
  apply brackets_paint
  intro c hc
  have : c.1 ∈ f.slots := Finset.mem_image_of_mem _ hc
  rw [hs, Finset.mem_singleton] at this
  subst j
  exact ha.chamber c hc

variable {t}

lemma Worthy.plain (w : t.Worthy R) (ho : q.shape.Ordinary) (f paint) :
    t.plain f paint = t.joint f paint :=
  congrArg _ (w.chamber ho f paint).symm

lemma Worthy.active (w : t.Worthy R) (hs : f.slots = {j})
    (ha : a.Legal f) (he : a.venue.quake j = q) :
    (t.joint f (a.sched.paint f)).Active R a j := by
  have hf : f.Nonempty := by
    have : f.slots.Nonempty := by simp [hs]
    exact Finset.image_nonempty.mp this
  exact ⟨w.sound, w.casts hf (brackets hs ha he), hs, he, fun _ => rfl⟩

lemma Worthy.active_plain (w : t.Worthy R) (ho : q.shape.Ordinary) (hs : f.slots = {j})
    (ha : a.Legal f) (he : a.venue.quake j = q) :
    (t.plain f (a.sched.paint f)).Active R a j := by
  rw [w.plain ho]
  exact w.active hs ha he

end Table
end FieldSetup.Scope.Quake

namespace Sunset

open FieldSetup.Scope.Quake

structure Tables (s : Sunset l) where
  table (q : l.Quake) (h) : q.Table h (s.ord q h)

structure Tables.Ready {s : Sunset l} (b : s.Tables) (R : Legend.Patch l) : Prop where
  worthy (q : l.Quake) (h) : s.Fits q → q.Divided → (b.table q h).Worthy R
  left (q : l.Quake) (h) (x : (q.bank false).Pair) (y : q.Pair) :
    x.label = y.label → Ident (x.string false) (y.string false) →
    (b.table (q.bank false) (h.bank false)).call x = (b.table q h).call y

end Sunset

end OAI.NumberTheory.Langlands.LatticeModifications
