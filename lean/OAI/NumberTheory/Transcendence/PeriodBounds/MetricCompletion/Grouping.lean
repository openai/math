module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Delay
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.LabelPermutations

/-!
# Grouping

D2 late birth & replicas into later blocks for D4.
Also H2 old/fresh synchronization helper.

Similar framing to PeriodBounds.GateCosts.Cart. Here we want a standard
page at a chosen birth-level, an identification in one gate
(between layers, not the raw registers), and access via perform
to all the birth-one semantics, rather than pricing raw operations.
No dependency on GateCosts.Cart.

See MetricCompletion.GroupingTheory for pins and conclusions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Reel
open scoped Alphabet

variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]

variable {F}

/-- View a list at stage n as a page, one X at each of the B sites.
The gate is from that standard page at stage zero.

H used at two colors: umber for old and cool for fresh. -/
structure Leaf (H : F.ReferenceChoice) (n : ℕ) (X : Type) [Alphabet X] (A : Reel F.sea.Reg) where
  born : A.birth ≤ n
  enter : (H.wrap.obj X).obj 0 ⇝ A.obj n

variable {n : ℕ} {A B : Reel F.sea.Reg} {X Y : Type} [Alphabet X] [Alphabet Y]

namespace Leaf

variable (H : F.ReferenceChoice)

def home (X : Type) [Alphabet X] : Leaf H 0 X (H.wrap.obj X) :=
  ⟨le_rfl, idG⟩

def bornAt (n : ℕ) (X : Type) [Alphabet X] :
    Leaf H n X ((H.wrap.obj X).delay n) where
  born := le_rfl
  enter :=
    Eq.ndrec (motive := fun k => (H.wrap.obj X).obj 0 ⇝ (H.wrap.obj X).obj k)
      idG (Nat.sub_self n).symm

variable {H}

def rename (L : Leaf H n X A) (e : Y ≃ X) : Leaf H n Y A :=
  ⟨L.born, (H.wrap.map e).g 0 ⨟ L.enter⟩

def pair (L : Leaf H n X A) (K : Leaf H n Y B) :
    Leaf H n (X × Y) (A ◇ B) :=
  ⟨max_le L.born K.born, invG ((H.wrap.zip X Y).g 0) ⨟ L.enter ⨷ K.enter⟩

def advance (L : Leaf H n X A) : Leaf H (n+1) (X × X) A :=
  ⟨L.born.trans (Nat.le_succ n), (L.pair L).enter ⨟ A.next L.born⟩

def press (L : Leaf H n X A) : F.room (H.wrap.obj X) ≃ F.room A :=
  tour le_rfl L.born L.enter

omit [Fact (FlagTests.FlagTemplateLaws F.C)] in
lemma dist_press (L : Leaf H n X A) (x y : F.room (H.wrap.obj X)) :
    dist (L.press x) (L.press y) = shrink n * dist x y := by
  simpa only [shrink_zero, div_one] using! dist_perform le_rfl L.born L.enter x y

abbrev moveGate (L : Leaf H n X A) (K : Leaf H n Y B)
    (g : (H.wrap.obj X).obj 0 ⇝ (H.wrap.obj Y).obj 0) :
    A.obj n ⇝ B.obj n :=
  invG L.enter ⨟ g ⨟ K.enter

/-- Physically do the label identification e at this stage. -/
def move (L : Leaf H n X A) (K : Leaf H n Y B) (e : X ≃ Y) :
    F.room A → F.room B :=
  perform L.born K.born (L.moveGate K ((H.wrap.map e).g 0))

variable (L : Leaf F.umber n X A)

def axis : Line (F.room A) where
  path t := L.press (F.beamLine X t)
  speed := shrink n * (F.beamLine X).speed
  dist_eq s t := by rw [dist_press, Line.dist_eq]; ring

def mount (x : F.A X) : F.room A :=
  L.press (F.R.embed x)

def addLabel [AddCommGroup X] :
    F.room (A ◇ A) → F.room (A ◇ A) :=
  (L.pair L).move (L.pair L) (shear id).symm

end Leaf

/-- Paired old and fresh presentation, including chosen statistic.
A group law is also carried along (for convenience). -/
structure PairedPresentation (A B : Reel F.sea.Reg) (n : ℕ) where
  X : Type
  [alpha : Alphabet X]
  [grp : AddCommGroup X]
  old : Leaf F.umber n X A
  fresh : Leaf F.cool n X B
  output : Type
  stat : X → output

namespace PairedPresentation

attribute [instance] alpha grp

def pair {A' B' : Reel F.sea.Reg} (x : PairedPresentation A B n) (y : PairedPresentation A' B' n) :
    PairedPresentation (A ◇ A') (B ◇ B') n where
  X := x.X × y.X
  old := x.old.pair y.old
  fresh := x.fresh.pair y.fresh
  output := x.output × y.output
  stat := Prod.map x.stat y.stat

/-- Compatibility when grouping into a later block. -/
structure Grows (x : PairedPresentation A B n) (y : PairedPresentation A B (n+1)) where
  label : y.X ≃+ x.X × x.X
  ans : y.output ≃ x.output × x.output
  mark (z) : ans (y.stat z) = Prod.map x.stat x.stat (label z)
  old : y.old = x.old.advance.rename label.toEquiv
  fresh : y.fresh = x.fresh.advance.rename label.toEquiv

/-- Marked reading, including arbitrary starting top via shift. -/
def reading (x : PairedPresentation A B n) (l t : ℝ) : F.room A :=
  x.old.mount (F.A.shift (F.A.read x.stat (t-l)) l)

end PairedPresentation

/-- Synchronized views at all levels from n. -/
structure SynchronizedViews (A B : Reel F.sea.Reg) (n : ℕ) where
  dated {m : ℕ} (h : n ≤ m) : PairedPresentation A B m
  grows {m} (h : n ≤ m) : (dated h).Grows (dated (h.trans (Nat.le_succ m)))

variable (F)

/-- A coherent operation between colors (for recentering). -/
structure LabelOperation where
  send {X : Type} [Alphabet X] [AddCommGroup X] (x : F.A X) : F.room (F.fresh X)
  retitle {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
      (e : X ≃+ Y) (x : F.A X) :
    send (run e.toEquiv x) = run (F.freshMap e.toEquiv) (send x)
  sync {X : Type} [Alphabet X] [AddCommGroup X] (x : F.A (X × X)) :
    send (Arena.refold 0 x) =
      emit (Nat.zero_le 0) (run (invG (F.freshZip X X)) (send x))

variable {F}

/-- Graph in room coordinates. -/
def LabelOperation.graph (s : F.LabelOperation) (t : PairedPresentation A B n) : Set (F.room A × F.room B) :=
  Set.range fun y => (t.old.mount y, t.fresh.press (s.send y))

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
