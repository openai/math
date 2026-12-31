module

public import OAI.NumberTheory.Langlands.LatticeModifications.Opera.Cue.Exchange
public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Intersection

/-!
# Exchange caption

The comparison's ordnance-indexed chamber and mixed books are the books of
the tables qualifying earning at the Seats here; the width inclusions
are palette inclusions; and compatibility of calls for Leg use implies
compatibility as needed by Pan (see also gate_compare).
We bundle these facts to facilitate verifying simultaneous uses,
including defeq matches.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade

open FieldSetup Scope.Quake Supply
open Wall Opera

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {c : Census} {j : ℕ} {q q' : l.Quake} {h : q.SoundWave} {h' : q'.SoundWave}
  {A : Ordnance (q.form h)} {A' : Ordnance (q'.form h')}

/-- The book to be read is a book with economic warranty on this palette:
at any Seat we can form the lens (pose) using it. -/
structure Vantage (border : Legend.Patch l) (t : q.Table h A)
    (f : Face) (m : Col → Bool × S.clock.Color) (d : A.ChartBook f) : Prop where
  worthy : t.Worthy border
  eq : t.book f ((score m).paint f) = d

def gate (J : S.Jog) (t : q.Table h A) (t' : q'.Table h' A')
    (cmp : A.Call → A'.Call → Prop) : Prop :=
  ∀ z z', J.Rel z z' → cmp (t.call z) (t'.call z')

variable {u : Cue l}

theorem chamber_vantage (e : Ensemble l c) (ord : q.shape.Ordinary)
    (fit : u.Fits q) {k : Crown (u.diadem q h)} (ok : c.accept k)
    (f : Face) (a : Col → S.clock.Color) :
    let A := u.A q h
    A.WTReady ∧
      Vantage (c.emblem l) (u.table k) f (left a) (A.alcove (surface h f a)) :=
  let w := e.worthy fit ok
  ⟨e.ready k, w, w.chamber ord _ _⟩

private theorem bank {s : Bool} {a : Col → S.clock.Color} {f g : Face}
    {m : Col → Bool × S.clock.Color} (h : Leads s f a g m) :
    Sunset.Tables.Bank f (score (left a)) g (score m) s :=
  ⟨h.subset, fun i hi => congrArg Prod.fst (h.agree i hi).symm,
    fun i hi => congrArg Prod.snd (h.agree i hi)⟩

/-- L bank after exchange = true, R bank before = false.
For comparing a cycle on L and its image on R via the joint setting (J).
Use with a Bonfire-backed Header (additional qualifications for exact-price
geometry and exchange). Gallery threshold also matters. -/
theorem crossing_vantage (e : Ensemble l c)
    (fit : u.Fits q) {b} (split : u.Splits q b) {fR fL fJ : Face}
    {lR lL : Col → S.clock.Color} {m : Col → Bool × S.clock.Color}
    (R : Leads false fR lR fJ m) (L : Leads true fL lL fJ m)
    (mix : Mixed q j fJ m)
    (v : (surface (h.bank false) fR lR).Valid)
    (v' : (surface (h.bank true) fL lL).Valid)
    {kR : Crown (u.diadem (q.bank false) (h.bank false))} (okR : c.accept kR)
    {kL : Crown (u.diadem (q.bank true) (h.bank true))} (okL : c.accept kL)
    {kJ : Crown (u.diadem q h)} (okJ : c.accept kJ)
    {H : (u.diadem q h).Header kJ.opens} (align : kJ.Aligned H) :
    let r := u.rattle q h kJ.opens
    let A := u.A q h
    let B : Ordnance r.dst := u.A (q.bank true) (h.bank true)
    let B' := B.usingLabels A.D
    let dA : Dial (q.form h) fR := surface (h.bank false) fR lR
    let dB : Dial r.dst fL := surface (h.bank true) fL lL
    let E : A.Edition fJ := u.mix H fJ (score m)
    let tR : (q.bank false).Table (h.bank false) A := u.table kR
    let tL : (q.bank true).Table (h.bank true) B' := u.table kL
    let tJ := u.table kJ

    r.Match A B' ∧ r.Exact A.N ∧
    A.WTReady ∧ B'.WTReady ∧ dA.Valid ∧ dB.Valid ∧
    H.Meets dA dB E (fR.extendTo fJ) (fL.extendTo fJ) ∧

    Vantage (c.emblem l) tR fR (left lR) (A.alcove dA) ∧
    Vantage (c.emblem l) tL fL (left lL) (B'.alcove dB) ∧
    Vantage (c.emblem l) tJ fJ m E.chart ∧
    gate (.cross false false) tR tJ Eq ∧
    gate (.cross false true) tL tJ (r.Responds id) := by
  have Rv := chamber_vantage e (q := q.bank false) rfl (fit.bank _) okR fR lR
  have Lv := chamber_vantage e (q := q.bank true) rfl (fit.bank _) okL fL lL
  refine ⟨u.rattle_match kJ.opens, split.rattle_exact kJ.opens,
    Rv.1, Lv.1, v, v', u.meets kJ H align (bank R) (bank L) v mix.brackets,
    Rv.2, Lv.2, ⟨e.worthy fit okJ, ?_⟩,
    fun _ _ h => u.left h, fun _ _ h => u.right kJ.opens fit h⟩
  rw [← u.folio_eq align]

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
