module

public import OAI.NumberTheory.Langlands.LatticeModifications.Markhouse.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Markhouse.Span.Angle.Flash
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Sunlet
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Comparing even at the explicit annual wires

Use with a stitched Year (Sleeve).
Specialization to Years of the rank coefficient type.
When the valuations are taken with an explicit identification at each
live formula through wires representing rulings on the annual sections,
even that identification is respected: comparison just uses
the a.e. identity change of wires.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Markhouse

open Pair.Illum DG ULPlan Supply Emission PIT Span.Angle
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} (f : Starlight) (U : UFrame I)
variable [Serre.Available.{0}]

omit [Serre.Available] in
private lemma raw_twice {C : Ac.{0}} {x y : C} (e : x = y) :
    jump x y ≫ₐ jump y x = aid x := by
  subst y
  rw [jump_self,Mor.aid_seq]

omit [Serre.Available] in
private lemma raw_map {A B : Ac.{0}} (F : AF A B) {x y : A} (e : x = y) :
    F.map (jump x y) = jump (F x) (F y) := by
  subst y
  rw [jump_self,jump_self,F.map_aid]

abbrev cash (x y : f.A U) : Mor x y :=
  (U.ranked _).map x y fun _ => jump _ _

def Paid (x y : f.A U) := ∀ᶠ i in U.f, x.rep i = y.rep i

lemma cash_twice {x y : f.A U} (e : Paid f U x y) :
    cash f U x y ≫ₐ cash f U y x = aid x := by
  unfold cash
  rw [← ULPlan.map_seq]
  exact (U.ranked _).map_congr_ae x x
    (e.mono (fun _ => raw_twice) : ∀ᶠ i in U.f, jump _ _ ≫ₐ jump _ _ = aid (x.rep i))

def coin {x y : f.A U} (e : Paid f U x y) : IsoA x y :=
  ⟨_,_,cash_twice f U e,cash_twice f U (e.mono fun _ => Eq.symm)⟩

abbrev row (x : Bench.thread U fun _ => f.B) :=
  (f.setting U).plan.totalIso _ ((f.setting U).ok x)

private lemma cash_row (x y)
    (e : Paid f U (f.via U x) (f.via U y))
    (a : ∀ᶠ i in U.f, (f.setting U).look x i = (f.setting U).look y i) :
    (rankedJump a).hom ≫ₐ (row f U y).hom =
      (row f U x).hom ≫ₐ (f.see U).map (cash f U (f.via U x) (f.via U y)) := by
  let s := f.setting U
  unfold Starlight.see cash
  rw [Stock.Step.functor_map]
  refine (s.plan.totalMap_hom _ _ (s.ok x) (s.ok y) _).trans ?_
  apply congrArg (fun w => (row f U x).hom ≫ₐ w)
  exact s.plan.map_congr_ae _ _ (e.mono fun _ h => (raw_map f.W.F h).symm)

private lemma paid_thread {x y : Bench.thread U fun _ => f.B}
    (e : ∀ᶠ i in U.f, x.1 i = y.1 i) : Paid f U (f.via U x) (f.via U y) :=
  e.mono fun _ h => congrArg (f.tight.bind.t.toAF.obj) h

structure Yearpair (f : Starlight) (U : UFrame I) where
  F : Face
  m : f.records I
  n : f.records I
  sew : Patchwork.Sew (f.years I) m
  c : Seal.Mode

namespace Yearpair
variable {f U}
variable (t : Yearpair f U)

abbrev P := span (f.years I) U t.m t.n t.sew t.F
abbrev L := f.bare U t.F t.m t.c
abbrev N := Objective.bare t.sew.y U t.F t.n t.c
abbrev finder [Db.Law] := StarFinder f U t.F t.m t.c

variable [Db.Law]
abbrev Y (f : Starlight) (U : UFrame I) :=
  Heart.coin (Heart.step U (f.setting U).H)
abbrev meter := rightMeter t.P t.c (Y f U)

abbrev flashLeft (g : t.finder) : (leftMeter t.P t.c (Y f U)).Ready :=
  g.ready

abbrev stack {t : Yearpair f U} (a : t.P.Angle t.c)
    (g : t.finder) (r : t.meter.Ready) (p : t.L.Token) :=
  a.Pulse (Y := Y f U) (t.flashLeft g) r p

abbrev spool (b : t.N.fol.Bound) x p h :=
  Folio.wire b x p h

abbrev wire (b : t.N.fol.Bound) x p h :=
  f.via U (t.spool b x p h)

abbrev snap (b : t.N.fol.Bound) (r : t.meter.Ready) x p h :
    IsoA (t.meter.Γ p (t.N.gen.obj x)) (f.see U (t.wire b x p h)) :=
  (r.snap x p h).trans (row f U (t.spool b x p h))

variable {t} (a : t.P.Angle t.c)
  (g : t.finder) (r : t.meter.Ready)
  (b : t.N.fol.Bound) (p : t.L.Token)

theorem has_stack (s : a.Square) (one : t.L.wt p = 1) : Nonempty (stack a g r p) :=
  a.flash _ _ _ s one

/-- Even their actual annual wires. -/
theorem paid (d : a.Dollar) (v) (h : t.L.fol.roll.live v p) :
    Paid f U (t.wire b (a.j.obj v) (a.here p) (a.live p v h)) (g.focus.full v p h) :=
  paid_thread f U (d p v)

variable {a g r p}

omit [Serre.Available] [Db.Law] in
private lemma glue {C : Ac} {v w x y z s o : C} {i : Mor v w} {l : Mor w x}
    {u : Mor v y} {r : Mor y z} {j : Mor z x} {L : Mor x s} {R : Mor z o} {p : Mor o s}
    (h : i ≫ₐ l = u ≫ₐ r ≫ₐ j) (e : j ≫ₐ L = R ≫ₐ p) :
    i ≫ₐ l ≫ₐ L = u ≫ₐ (r ≫ₐ R) ≫ₐ p := by
  rw [← Mor.seq_assoc, h, Mor.seq_assoc, Mor.seq_assoc, e, Mor.seq_assoc]

/-- Even over the identity of those wires. -/
theorem view (d : a.Dollar) (k : stack a g r p)
    (v) (h : t.L.fol.roll.live v p) :
    ((flashback k).app (t.L.gen.obj v)).hom ≫ₐ (g.snapIso v p h).hom =
      (t.meter.Γ (a.here p)).map (a.ferries v).hom ≫ₐ
        (t.snap b r (a.j.obj v) (a.here p) (a.live p v h)).hom ≫ₐ
        (f.see U).map (coin f U (paid a g b p d v h)).hom := by
  obtain ⟨ae,_⟩ := k.pinned v
  let sedge := cash_row f U (t.spool b _ _ (a.live p v h)) (g.focus.l.wire v p h)
    (paid a g b p d v h) ae
  exact glue (flashes k v ae h) sedge

end Yearpair

/-!
## Rank era paydesk

Issuance certificate interface. Use with both closures `legacy`, `warrant`,
and with Licence. Also see Tale.
-/

open FolioSleeve

variable {f U}

structure Paydesk (t : Yearpair f U) (s : ℕ → ℕ) (π : (I → Tokens) → Prop) where
  age : ∃ p d, (f.years I).Age U p s d t.F t.m
  age' : ∃ p d, t.sew.y.Age U p s d t.F t.n
  policy : Regalia t.P.right s π
  ordinary : DryFit t.P.right π
  a : t.P.Angle t.c
  square : a.Square
  dollar : a.Dollar

abbrev booklet (f : Starlight) (p : Shears U) (m n : f.records I) (w : Shears.Rolls (f.years I))
    (F : Face) (c : Seal.Mode) : Yearpair f U :=
  ⟨F,m,n,p.sew _ m w,c⟩

/-- Use with `legacy` and `warrant`. -/
lemma paydesk {p : Shears U} {m n w F r vol}
    (h : p.Weal (f.years I) m n w F r vol)
    (war : Warranty (span (f.years I) U m n (p.sew _ m w) F) p.dims (policy p))
    {v d} (entry : (f.years I).Age U v p.dims d F m)
    (e : Epoch (K := f.K) ⟨f.years I,U,F,m⟩ p.dims) (c : Seal.Mode) :
    Nonempty (Paydesk (booklet f p m n w F c) p.dims (policy p)) := by
  obtain ⟨a,ha⟩ := war.angle c
  exact ⟨⟨⟨_,_,entry⟩,⟨_,_,h.new.age⟩,war.toRegalia,war.dryFit,a,ha,
    a.dollar e.cast (batchAE _ h.mark h.payment)⟩⟩

namespace Paydesk

variable {t : Yearpair f U} {s : ℕ → ℕ} {π : (I → Tokens) → Prop}
  (D : Paydesk t s π)

/-! ## Authorized width appointment -/

def tester (p : t.L.Token) :=
  (FullTest.stock t.P.right π).book.ok (D.a.here p).val

def seat (v : t.L.Seed) :=
  π (D.a.j.obj v).1.val.w

lemma root : D.seat t.L.root :=
  D.ordinary.vertex _ (.of_forall fun _ t h => (Finset.notMem_empty t h).elim)

lemma seated (v) (a : D.seat v) b :
    D.seat (t.L.fol.plus v b) := a

lemma sun {w} (u : t.L.edict.Sunlet w 0) :
    D.tester u.packet := by
  refine D.ordinary.packet (D.a.ok u.packet) (.of_forall fun i => ⟨?_,?_⟩)
  · change ((Batch.word _ _).use i).Plain
    rw [Batch.use_word]
    exact (u.steps i).plain
  · exact ⟨(),(congrFun (Batch.use_word _ _) i).trans
      (Batch.word_term (N := t.P.left.M.N) _ (fun _ => tUnit _) i ()).symm⟩

end Paydesk

end OAI.NumberTheory.Langlands.LatticeModifications.Markhouse
