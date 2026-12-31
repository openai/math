module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Beam
public import OAI.NumberTheory.Langlands.RankSub
public import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Closed subscreens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {S : Static}

/-- A rank-closed sublattice containing static data, stable under gates
and extension by fresh wires. -/
structure Canvas (X : Screen S) where
  allow (A : Alphabet) : Set (X.Cut A)
  sub (A) : IsRankSub (allow A)
  st {A} (d : S.Cut A) : X.st d ∈ allow A
  push {A B} (p : Port A B) {x : X.Cut A} : x ∈ allow A → X.push p x ∈ allow B

namespace Canvas

variable {X : Screen S} (C : Canvas X)

/-- Allowed cuts. -/
@[ext] structure Cut (A : Alphabet) where
  val : X.Cut A
  mem : val ∈ C.allow A

namespace Cut

variable {C} {A B : Alphabet}

theorem val_injective : Function.Injective (val : C.Cut A → _) :=
  fun _ _ ↦ Cut.ext

instance : Lattice (C.Cut A) :=
  letI : LE (C.Cut A) := ⟨fun x y ↦ x.val ≤ y.val⟩
  letI : LT (C.Cut A) := ⟨fun x y ↦ x.val < y.val⟩
  letI : Max (C.Cut A) := ⟨fun x y ↦ ⟨_, (C.sub _).sup_mem x.mem y.mem⟩⟩
  letI : Min (C.Cut A) := ⟨fun x y ↦ ⟨_, (C.sub _).inf_mem x.mem y.mem⟩⟩
  val_injective.lattice val Iff.rfl Iff.rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Ranked (C.Cut A) where
  rk x := rk x.val
  rk_strictMono x y h := rk_strictMono (show x.val < y.val from h)
  rk_sup_add_rk_inf x y := rk_sup_add_rk_inf x.val y.val

open scoped RankMetric in
instance : RankCC (C.Cut A) := by
  let := Ranked.metricSpace (C.Cut A)
  let := Ranked.metricSpace (X.Cut A)
  have iso : Isometry (val : C.Cut A → _) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  have : CompleteSpace (C.Cut A) := by
    apply completeSpace_of_isComplete_univ
    apply iso.isUniformInducing.isComplete_iff.mp
    rw [Set.image_univ]
    have : Set.range (val : C.Cut A → _) = C.allow A := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact y.mem, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩
    rw [this]
    exact (C.sub A).isClosed.isComplete
  exact RankMetric.rankCC_of_completeSpace _

instance : CompleteLattice (C.Cut A) :=
  letI : BoundedOrder (C.Cut A) := {
    top := ⟨_, (C.sub _).top_mem⟩
    bot := ⟨_, (C.sub _).bot_mem⟩
    le_top x := show x.val ≤ ⊤ from le_top
    bot_le x := show ⊥ ≤ x.val from bot_le
  }
  Ranked.completeLattice _

instance : CutOK (C.Cut A) where
  rk_bot := CutOK.rk_bot (α := X.Cut A)

end Cut

/-- The induced screen. -/
@[instance_reducible] def screen : Screen S where
  rank := X.rank
  rank_spec := X.rank_spec
  Cut := C.Cut
  rk_top := X.rk_top
  push p x := ⟨_, C.push p x.mem⟩
  push_refl x := Cut.ext (X.push_refl x.val)
  push_trans p q x := Cut.ext (X.push_trans p q x.val)
  rk_push p x := X.rk_push p x.val
  push_top p := Cut.ext (X.push_top p)
  push_bot p := Cut.ext (X.push_bot p)
  push_inf p x y := Cut.ext (X.push_inf p x.val y.val)
  push_sup p x y := Cut.ext (X.push_sup p x.val y.val)
  st d := ⟨_, C.st d⟩
  rk_st := X.rk_st
  st_top := Cut.ext X.st_top
  st_bot := Cut.ext X.st_bot
  st_inf c d := Cut.ext (X.st_inf c d)
  st_sup c d := Cut.ext (X.st_sup c d)
  st_push p d := Cut.ext (X.st_push p d)
  indep h x d := X.indep h x.val d

def beam : Beam C.screen X where
  cut := Cut.val
  monotone h := h
  bound _ := ⟨1, zero_le_one, fun _ _ _ ↦ by rw [one_mul]; exact le_rfl⟩
  cut_push _ _ := rfl
  cut_st _ := rfl
  cut_box _ _ _ := rfl
  cut_hull _ _ _ := rfl

variable {A : Alphabet}

@[simp] theorem rank_screen : C.screen.rank = X.rank := rfl
@[simp] theorem rk_beam (x : C.screen.Cut A) : rk (C.beam.cut x) = rk x := rfl

theorem beam_exact : C.beam.Exact :=
  fun _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Factor a beam if it lands in the sublattice. -/
def factor {Y : Screen S} (b : Beam Y X) (h : ∀ B (y : Y.Cut B), b.cut y ∈ C.allow B) :
    Beam Y C.screen where
  cut y := ⟨_, h _ y⟩
  monotone hg := b.monotone hg
  bound := b.bound
  cut_push p y := Cut.ext (b.cut_push p y)
  cut_st d := Cut.ext (b.cut_st d)
  cut_box hp y d := Cut.ext (b.cut_box hp y d)
  cut_hull hp y d := Cut.ext (b.cut_hull hp y d)

end Canvas
end OAI.NumberTheory.Langlands.GaloisReciprocity
