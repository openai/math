module

public import OAI.NumberTheory.Langlands.Obs
import OAI.CategoryTheory.Langlands.ExactChainBasic
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Recognizing positive quotients: grid logic

Say the screen sees cuts if a high-low triangle exists reading the
cokernel whenever the bottom evaluation of a cone would pass tests.
Here we don't mention prices. We show this (together with lacing on
positives, cohomology and detection) suffices to give the full
recognition and descent calculus. In applications we prove more:
designated cuts are such readings, over a whole pricing interval.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Screen

open CategoryTheory.Langlands

open _root_.CategoryTheory Limits
open scoped Ac

variable {s : Format} {C : TriCat.{0}} {E : Ac.{0}} (R : Screen s C E)

abbrev Pos (X : C) := R.grid.Pos (C.pack X)

/-- Virtual phase at least n. -/
def Up (n : ℤ) (X : C) : Prop :=
  ∀ i (j : ℤ), -j < n → IsZeroA (obs (R.view i) X j)

def Down (n : ℤ) (X : C) : Prop :=
  ∀ i (j : ℤ), n < -j → IsZeroA (obs (R.view i) X j)

def Blank (X : C) : Prop :=
  ∀ i j, IsZeroA (obs (R.view i) X j)

def Tests [Abel E] (X : C) : Prop :=
  ∀ t, ExactChain (R.grid.edge (C.pack X) t)

def Ready [Abel E] (X : C) : Prop :=
  R.Up 0 X ∧ R.Tests X


structure Sees [Abel E] : Prop where
  cohom (i) : (R.view i).Cohom
  detect {X} : R.Blank X → IsZero X
  tests {X} : R.Pos X → R.Tests X
  splits {X} : R.Ready X → ∃ H L, C.ext H X L ∧ R.Up 1 H ∧ R.Pos L


variable {R} {X Y Z : C} {n : ℤ}

theorem pos_iff : R.Pos X ↔ R.Up 0 X ∧ R.Down 0 X :=
  ⟨fun h => ⟨fun i j hj => (h i).1 j (by exact_mod_cast hj),
    fun i j hj => (h i).2 j (by exact_mod_cast hj)⟩,
    fun h i => ⟨fun j hj => h.1 i j (by exact_mod_cast hj),
      fun j hj => h.2 i j (by exact_mod_cast hj)⟩⟩

theorem Pos.up (h : R.Pos X) : R.Up 0 X := (pos_iff.mp h).1

theorem Pos.down (h : R.Pos X) : R.Down 0 X := (pos_iff.mp h).2

theorem pos_iff_zero :
    R.Pos X ↔ ∀ i j, j ≠ 0 → IsZeroA (obs (R.view i) X j) := by
  rw [pos_iff]
  constructor
  · intro h i j hj
    rcases hj.lt_or_gt with m|m
    · exact h.2 i j (by omega)
    · exact h.1 i j (by omega)
  · intro h
    exact ⟨fun i j hj => h i j (by omega), fun i j hj => h i j (by omega)⟩


theorem Pos.blank (h : R.Pos X) (hz : ∀ i, IsZeroA ((R.view i).sample X)) :
    R.Blank X := by
  intro i j
  rcases eq_or_ne j 0 with rfl|hj
  · simpa only [obs_zero] using hz i
  · exact pos_iff_zero.mp h i j hj

theorem Pos.of_iso (h : R.Pos X) (e : X ≅ Y) : R.Pos Y :=
  fun i => ⟨(h i).1.of_iso e, (h i).2.of_iso e⟩

theorem Up.zero (h : R.Up 1 X) (i) : IsZeroA ((R.view i).sample X) := by
  simpa only [obs_zero] using h i 0 (by decide)

theorem Up.shift (h : R.Up n X) (j) : R.Up (n+j) (C.shift X j) :=
  fun i k hk => (h i (j+k) (by omega)).of_iso (obsShift _ _ _ _)

theorem Down.shift (h : R.Down n X) (j) : R.Down (n+j) (C.shift X j) :=
  fun i k hk => (h i (j+k) (by omega)).of_iso (obsShift _ _ _ _)

variable [Abel E]

def Cohom (R : Screen s C E) : Prop := ∀ i, (R.view i).Cohom

namespace Cohom

variable (co : R.Cohom)
include co

theorem up (t : C.ext X Y Z) (hx : R.Up n X) (hz : R.Up n Z) : R.Up n Y :=
  fun i j hj => (co i).obs_zero_mid t (hx i j hj) (hz i j hj)

theorem down (t : C.ext X Y Z) (hx : R.Down n X) (hz : R.Down n Z) : R.Down n Y :=
  fun i j hj => (co i).obs_zero_mid t (hx i j hj) (hz i j hj)

theorem pos (t : C.ext X Y Z) (hx : R.Pos X) (hz : R.Pos Z) : R.Pos Y :=
  pos_iff.mpr ⟨co.up t hx.up hz.up, co.down t hx.down hz.down⟩

theorem cone_up (t : C.ext X Y Z) (hx : R.Up n X) (hy : R.Up n Y) : R.Up n Z :=
  co.up (t.rot (C.shift_one _)) hy (fun i j hj => hx.shift 1 i j (by omega))

theorem fib_down (t : C.ext X Y Z) (hy : R.Down n Y) (hz : R.Down n Z) : R.Down n X :=
  co.down (t.rot' (C.shift_neg_one _)) (fun i j hj => hz.shift (-1) i j (by omega)) hy

theorem cone_down (t : C.ext X Y Z) (hx : R.Down n X) (hy : R.Down n Y) : R.Down (n+1) Z :=
  co.down (t.rot (C.shift_one _)) (fun i j hj => hy i j (by omega)) (hx.shift _)

theorem fib_up (t : C.ext X Y Z) (hy : R.Up n Y) (hz : R.Up n Z) : R.Up (n + -1) X :=
  co.up (t.rot' (C.shift_neg_one _)) (hz.shift _) (fun i j hj => hy i j (by omega))


variable {f : X ⟶ Y} {g : Y ⟶ Z} (t : C.tri f g)
include t

theorem epic (hx : R.Up 0 X) (i) : ((R.view i).onTri g).Epic :=
  (co i).epic' t (hx i _ (by decide))


theorem iso (hx : R.Up 1 X) (i) : ((R.view i).onTri g).IsIso :=
  ((co i).monic' t (hx.zero i)).isIso ((co i).epic' t (hx i _ (by decide)))

theorem cone (h : R.grid.Mono (C.packMor f)) : R.Pos Z := by
  have a : R.Pos X := h.source
  have b : R.Pos Y := h.target
  refine pos_iff.mpr ⟨co.cone_up t.ext a.up b.up, ?_⟩
  intro i j hj
  by_cases he : j = -1
  · subst j
    obtain ⟨k, v⟩ := t.rot' (C.shift_neg_one _)
    have zero := ((co i).pair v).monic_iff.mp (h.monic i)
    exact ((co i).monic v (b.down _ _ (by decide))).cancel.mp
      (by erw [zero, Mor.seq_zero, Mor.seq_zero])
  · exact co.cone_down t.ext a.down b.down i j (by omega)

theorem fiber (h : R.grid.Epi (C.packMor g)) : R.Pos X := by
  have b : R.Pos Y := h.source
  have c : R.Pos Z := h.target
  refine pos_iff.mpr ⟨?_, co.fib_down t.ext b.down c.down⟩
  intro i j hj
  by_cases he : j = 1
  · subst j
    obtain ⟨k, v⟩ := t.rot (C.shift_one _)
    have zero := ((co i).pair v).epic_iff.mp (h.epic i)
    exact (co.epic v b.up i).cancel.mp (by erw [zero, Mor.zero_seq, Mor.zero_seq])
  · exact co.fib_up t.ext b.up c.up i j (by omega)

theorem tests_iff (hx : R.Up 0 X) : R.grid.Accepts (C.packMor f) ↔ R.Tests Z :=
  forall_congr' fun _ => ExactMod.quotient_iff (fun _ => (R.view _).onTri g)
    (fun _ => co.epic t hx _) (fun _ => ((co _).pair t).range.symm)
    (fun _ => (AT.natural _ (C.packMor g)).symm)

theorem tests (hx : R.Up 1 X) : R.Tests Y ↔ R.Tests Z :=
  forall_congr' fun _ => ExactChain.iso_iff
    (fun _ => (co.iso t hx _).iso)
    (fun _ => (AT.natural _ (C.packMor g)).symm)

theorem ready (hx : R.Pos X) (hy : R.Pos Y) (ha : R.grid.Accepts (C.packMor f)) :
    R.Ready Z := ⟨co.cone_up t.ext hx.up hy.up, (co.tests_iff t hx.up).mp ha⟩

theorem coker {H L : C} {j : H ⟶ Z} {k : Z ⟶ L}
    (u : C.tri j k) (hx : R.Pos X) (hy : R.Pos Y) (hH : R.Up 1 H) (hL : R.Pos L) :
    R.grid.Coker (C.packMor f) (C.packMor (g ≫ k)) := by
  refine ⟨⟨hy, hL, fun i => ?_⟩, hx, fun i => ?_⟩
  · change ((R.view i).onTri _).Epic
    rw [AF.onTri_comp]
    exact (co.epic t hx.up i).seq (co.iso u hH i).epic
  · change ExactA _ ((R.view i).onTri _)
    erw [AF.onTri_comp, ExactA.seq_mono (co.iso u hH i).monic]
    exact (co i).pair t

end Cohom

omit [Abel E] in
theorem blank_of_zero (h : IsZero X) : R.Blank X := by
  intro i j
  have z : IsZero (C.shift X j) := TriCat.shift_ind (p := fun j => IsZero (C.shift X j))
    (by simpa) (fun n => (C.susp_shift _ n).isZero_iff.symm) _
  exact (R.view i).map_isZero (z.eq_of_src _ _)

omit [Abel E] in
theorem Blank.pos (hx : R.Blank X) : R.Pos X := pos_iff_zero.mpr fun _ _ _ => hx ..

theorem Sees.co (h : R.Sees) : R.Cohom := h.cohom

theorem Sees.good (h : R.Sees) : R.grid.Good where
  zero := (blank_of_zero (isZero_zero C)).pos
  of_iso a e := Pos.of_iso a e.untri
  ext a c t := h.co.pos t a c
  cone := h.co.cone
  fiber := h.co.fiber
  short t a c i := (h.cohom i).short t (a i).1 (c i).2
  detect a hz := h.detect (Pos.blank a hz)
  tests := h.tests
  realize {x y f} hx hy ha := by
    obtain ⟨Z, g, t⟩ := C.cone f.untri
    obtain ⟨H, L, ⟨j, k, u⟩, hH, hL⟩ := h.splits (h.co.ready t hx hy ha)
    refine ⟨_, _, h.co.coker t u hx hy hH hL, ?_⟩
    change f.untri ≫ g ≫ k = 0
    rw [← Category.assoc, t.comp, zero_comp]


theorem tests_of_up (hx : R.Up 1 X) : R.Tests X := by
  intro t
  have zero i : IsZeroA (R.grid.eval (s.atTerm t i) (C.pack X)) := hx.zero _
  constructor
  · exact Mor.monic_iff.mpr fun a _ => (zero _).all_eq_zero a
  · intro i a
    constructor
    · intro _
      exact ⟨0, by rw [(zero _).all_eq_zero a]; exact (zero _).all_eq_zero _⟩
    · intro _
      exact (zero _).all_eq_zero _

theorem Up.ready (hx : R.Up 1 X) : R.Ready X :=
  ⟨fun i j hj => hx i j (by omega), tests_of_up hx⟩

theorem Pos.ready_shift (hx : R.Pos X) : R.Ready (C.shift X 1) :=
  Up.ready (hx.up.shift 1)

theorem Sees.ready (h : R.Sees) (hx : R.Pos X) : R.Ready X :=
  ⟨hx.up, h.tests hx⟩

/-- Splitting behavior at tight edges; used on positives and their shifts. -/
theorem Sees.tight (h : R.Sees) (t : C.ext X Y Z) (hx : R.Up 1 X) (hz : R.Pos Z) :
    (R.Down 0 Y → IsZero X) ∧ (R.Up 1 Y → IsZero Z) := by
  constructor
  · intro low
    have d := h.co.fib_down t low hz.down
    apply h.detect
    intro i j
    by_cases hj : 0 < -j
    · exact d i j hj
    · exact hx i j (by omega)

  · intro high
    have u := h.co.cone_up t hx high
    exact h.detect (hz.blank u.zero)

theorem Cohom.shift_back (co : R.Cohom) (t : C.ext X Y Z)
    (hx : R.Up 1 X) (hy : R.Down 1 Y) (hz : R.Pos Z) :
    R.Pos (C.shift X (-1)) := by
  rw [pos_iff, show (0 : ℤ) = 1 + -1 by norm_num]
  exact ⟨hx.shift (-1),
    (co.fib_down t hy (fun i j hj => hz.down i j (by omega))).shift (-1)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Screen
