module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Configurations and atlases

A system of possible edge arrays on finite vertex sets decorated with
phases. "Possible" = realized on the support.
Below we will find state-space presentations of such systems;
the initial presentation on support only will be called an atlas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Topology

structure Arrays (T Y : Type) where
  possible {I : Type} [Finite I] (s : I → T) (e : I → I → Y) : Prop

variable {T Y : Type}

/-- Restrictions ignore the dummy loops. -/
def Restricts {I J : Type} (e : J → J → Y) (f : I → J) (v : I → I → Y) : Prop :=
  ∀ i j, i ≠ j → e (f i) (f j) = v i j

structure Arrays.Good [Add T] [TopologicalSpace Y] (A : Arrays T Y) : Prop where
  closed {I : Type} [Finite I] (s : I → T) : IsClosed {e | A.possible s e}
  exists_array {I : Type} [Finite I] (s : I → T) : ∃ e, A.possible s e
  translate {I : Type} [Finite I] {s : I → T} {e} : A.possible s e →
    ∀ t, A.possible (fun i => t + s i) e
  restrict {I J : Type} [Finite I] [Finite J] {s : I → T} {t : J → T} {e v} :
    A.possible t e → (f : I ↪ J) → (∀ i, t (f i) = s i) → Restricts e f v →
    A.possible s v
  glue {I J K : Type} [Finite I] [Finite J] [Finite K] {s : I → T} {t : J → T} {u v} :
    A.possible s u → A.possible t v → (f : I ↪ K) → (g : J ↪ K) →
    (range f ∩ range g).Subsingleton →
    (z : K → T) → (∀ i, z (f i) = s i) → (∀ j, z (g j) = t j) →
    ∃ e, A.possible z e ∧ Restricts e f u ∧ Restricts e g v

variable [TopologicalSpace T] [TopologicalSpace Y]

structure Atlas (A : Arrays T Y) where
  X : Type
  [top : TopologicalSpace X]
  [t2 : T2Space X]
  s : X → T
  k : X → X → Y
  proper : IsProperMap s
  continuous : Continuous (Function.uncurry k)
  sep {x y} : s x = s y → (∀ z, k x z = k y z) → x = y
  possible {I : Type} [Finite I] (t : I → T) (e) :
    A.possible t e ↔ ∃ x : I → X, (∀ i, s (x i) = t i) ∧ (∀ i j, i ≠ j → k (x i) (x j) = e i j)

attribute [instance] Atlas.top Atlas.t2

variable [AddGroup T] {A : Arrays T Y}

/-- A topological group acting on a state atlas, including all gauges. -/
structure Atlas.Action (M : Atlas A) where
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [topGroup : IsTopologicalGroup G]
  [t2 : T2Space G]
  t : G → T
  act : G → M.X → M.X
  t_mul (a b) : t (a * b) = t a + t b
  act_one (x) : act 1 x = x
  act_mul (a b x) : act (a * b) x = act a (act b x)
  proper : IsProperMap t
  continuous : Continuous (Function.uncurry act)
  phase (a x) : M.s (act a x) = t a + M.s x
  edge (a x y) : M.k (act a x) (act a y) = M.k x y
  faithful : Function.Injective act
  trans (x y) : ∃ a, act a x = y
  recovery {I : Type} (x y : I → M.X) (u : T) :
    (∀ z, ∀ s : Finset I, ∃ i ∉ s, x i = z) →
    (∀ i, M.s (y i) = u + M.s (x i)) →
    (∀ i j, i ≠ j → M.k (y i) (y j) = M.k (x i) (x j)) →
    ∃ a, t a = u ∧ ∀ i, y i = act a (x i)

attribute [instance] Atlas.Action.group Atlas.Action.top Atlas.Action.topGroup Atlas.Action.t2

/-- Symmetries of an atlas, statement. -/
def ActionResult : Prop :=
  ∀ {T Y : Type} [AddGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T] [T2Space T]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {A : Arrays T Y}, A.Good →
    ∀ M : Atlas A, Nonempty M.Action

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
