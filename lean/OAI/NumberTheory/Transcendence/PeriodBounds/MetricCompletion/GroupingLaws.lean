module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Grouping

/-!
# Grouping conclusions

Includes D2 anchor-line claims (see also MetricCompletion.Bar for the parallel-set results).
Leaf presentation: any block, including a synchronized list and higher
grouping using any number of replicas. Records consistency for lists via
SynchronizedViews. Grouping is also for D4; an arena in grouped coordinates uses the
same control laws, even for aperture `n`, in corresponding distance units.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Reel
open scoped Alphabet

namespace ThermalInput

variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]

/-- Press laws. On gates: exact compatibility with all gate relocations is
already `perform_seq` (with `perform_gate` to use a Reel gate).
Here are pins in particular. -/
structure GroupingLaws (H : F.ReferenceChoice) : Prop where
  home {X : Type} [Alphabet X] (x : F.room (H.wrap.obj X)) :
    (Leaf.home H X).press x = x
  pair {n X Y A B} [Alphabet X] [Alphabet Y]
      (L : Leaf H n X A) (K : Leaf H n Y B)
      (x : F.room (H.wrap.obj X)) (y : F.room (H.wrap.obj Y)) :
    (L.pair K).press (run (H.wrap.zip X Y) (x ⊠ y)) = L.press x ⊠ K.press y
  move {n X Y A B} [Alphabet X] [Alphabet Y]
      (L : Leaf H n X A) (K : Leaf H n Y B) (e : X ≃ Y)
      (x : F.room (H.wrap.obj X)) :
    L.move K e (L.press x) = K.press (run (H.wrap.map e) x)

variable {F}

structure Imposed {n X A} [Alphabet X] (L : Leaf F.umber n X A) : Prop where
  speed : L.axis.speed ^ 2 = width X / 2 ^ n
  mount_anchor (t : ℝ) : L.mount (F.A.anchor X t) = L.axis t
  dist_mount (x y : F.A X) : dist (L.mount x) (L.mount y) = shrink n * dist x y
  injective : Function.Injective L.mount
  wMap : WMap L.mount
  range : Set.range L.mount = L.axis.parallel
  pair {Y B} [Alphabet Y] (K : Leaf F.umber n Y B) :
    (L.pair K).axis = L.axis.pack K.axis
  tensor {Y B} [Alphabet Y] (K : Leaf F.umber n Y B) (x : F.A X) (y : F.A Y) :
    (L.pair K).mount (x ⊠ y) = L.mount x ⊠ K.mount y
  move {Y B} [Alphabet Y] (K : Leaf F.umber n Y B) (e : X ≃ Y) (x : F.A X) :
    L.move K e (L.mount x) = K.mount (run e x)
  fix_line (e : F.J → ∀ i, Equiv.Perm (F.page 0 X i)) (t : ℝ) :
    perform L.born L.born (L.moveGate L (F.highPerm X 0 e).gate) (L.axis t) =
      L.axis t

  shift (x : F.A X) (s : ℝ) :
    L.mount (F.A.shift x s) = L.axis.shift s (L.mount x)
  length (x : F.A X) : -L.axis.pos.bus (L.mount x) = F.A.length x / 2 ^ n

  one (h : Nat.card X = 1) :
    Subsingleton (F.room A) ∧ L.axis.parallel = Set.univ

/-- Same semantics in every grouping. -/
structure GroupingInvariant {A B n} (T : SynchronizedViews (F := F) A B n) : Prop where
  axis {m} (h : n ≤ m) : (T.dated h).old.axis = (T.dated le_rfl).old.axis
  addLabel {m} (h : n ≤ m) : (T.dated h).old.addLabel = (T.dated le_rfl).old.addLabel
  reading {m} (h : n ≤ m) {l t : ℝ} (ht : l ≤ t) :
    (T.dated h).reading l t = (T.dated le_rfl).reading l t
  errand {m} (h : n ≤ m) (s : F.LabelOperation) :
    s.graph (T.dated h) = s.graph (T.dated le_rfl)

def PairedPresentation.tomorrow {A B n} (x : PairedPresentation (F := F) A B n) :
    PairedPresentation A B (n+1) where
  X := x.X × x.X
  old := x.old.advance
  fresh := x.fresh.advance
  output := x.output × x.output
  stat := Prod.map x.stat x.stat

variable (F)

structure JointSelection : Prop where
  umber : F.GroupingLaws F.umber
  cool : F.GroupingLaws F.cool
  imposed {n X A} [Alphabet X] (L : Leaf F.umber n X A) : Imposed L
  single_physical {X : Type} [Alphabet X] (h : Nat.card X = 1) (m : ℕ) :
    Subsingleton (Dome F.C F.Bin (F.page m X)) ∧
      Subsingleton (F.sea.Lake ((F.old X).obj m))
  law {n A B} (T : SynchronizedViews (F := F) A B n) : GroupingInvariant T
  continuation {n A B} (x : PairedPresentation (F := F) A B n) :
    ∃ T : SynchronizedViews A B n, T.dated le_rfl = x ∧
      ∀ m (h : n ≤ m), T.dated (h.trans (Nat.le_succ m)) = (T.dated h).tomorrow
  pair {n m A B A' B'} (T : SynchronizedViews (F := F) A B n) (S : SynchronizedViews A' B' m) :
    ∃ P : SynchronizedViews (A ◇ A') (B ◇ B') (max n m), ∀ k (h : n ≤ k) (g : m ≤ k),
      P.dated (max_le h g) = (T.dated h).pair (S.dated g)

end ThermalInput

structure GroupingTheory : Prop where
  vitreous : OriginalSpaceLaws
  bind [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] :
    F.JointSelection

end OAI.NumberTheory.Transcendence.PeriodBounds
