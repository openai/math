module

public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
public import OAI.NumberTheory.Langlands.UFrame.Branch
public import OAI.NumberTheory.Langlands.ULPlan.Family
public import OAI.NumberTheory.Langlands.UFrame.RankedFlat
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Flash: merging nested clasps

Here is our device to compare sections under a branch, by comparing
component evaluations according to prescribed placements.

Each step (measured ultralimit) is made of components. A branch compares
each old component with a step on the new components over it (a row).
To compare whole steps we flatten: two exact length-preserving functors
to the combined step, over the iterated-ultrafilter index. We can then
give a *placement* for objects: for each old component we choose an
identification with new components (in the row), yielding an
identification in the combined step. We control all arrows in the
combined step according to this placement.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open Filter
open scoped Ac

variable [Serre.Available.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

/-- Device comparing steps `A` and `B` according to branch `b`. -/
structure Flash (A : I → Heart) (b : U.Branch V) (B : J → Heart) where
  E (i : I) : AF (A i).C (Heart.step (b.over i) B).C
  ae : ∀ᶠ i in U.f, (E i).Scales 1

namespace Flash

abbrev combined (b : U.Branch V) (B : J → Heart) : Heart :=
  Heart.step (U.bind b.over) (fun ij => B ij.2)

abbrev nested (b : U.Branch V) (B : J → Heart) : Heart :=
  Heart.step U (fun i => Heart.step (b.over i) B)

variable {A : I → Heart} {b : U.Branch V} {B : J → Heart}
variable (F : Flash A b B)

local notation "P" => Heart.plan U A
local notation "Q" => Heart.plan V B
local notation "N" => Heart.plan U (fun i => Heart.step (b.over i) B)
local notation "Z" => Heart.plan (U.bind b.over) (fun ij => B (Sigma.snd ij))

theorem pass : (P).PassFamily N id F.E := by
  refine (P).pass_family N id F.E tendsto_id ?_ (F.ae.mono fun _ hi => hi.exact) ?_
  · rintro X ⟨c,h⟩
    refine ⟨c, ?_⟩
    filter_upwards [F.ae,h] with i hi hx
    exact (hi.len_eq _).le.trans hx
  · filter_upwards [F.ae] with i hi
    exact fun X => congrArg ENNReal.ofReal (hi.len_eq X)

@[instance_reducible]
def loft : AF (P).cat (N).cat :=
  (P).sendFamily N id F.E F.pass

theorem loft_map (X Y : (P).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    F.loft.map ((P).map X Y f) =
      (N).map (F.loft X) (F.loft Y) (fun i => (F.E i).map (f i)) :=
  (P).sendFamily_map N id F.E F.pass X Y f

theorem loft_sub (X : (P).cat) (s : ∀ i, Sb (X.rep i)) :
    F.loft.sub ((P).sub X s) =
      (N).sub (F.loft X) (fun i => (F.E i).sub (s i)) :=
  (P).sendFamily_sub N id F.E F.pass X s

theorem loft_scales : F.loft.Scales 1 :=
  (P).send_scales N _ F.pass

variable (b B)

/-- To the combined step by flattening. -/
abbrev fl : AF (N).cat (Z).cat :=
  U.rankedFlat b.over (fun _ j => (B j).C)

theorem fl_scales : (fl b B).Scales 1 := U.rankedFlat_scales ..

abbrev re : (U.bind b.over).Reindex V :=
  ⟨fun ij => ij.2, fun _ h => U.eventually_bind.mpr (b.eventually_iff.mp h)⟩

/-- New step to combined step, on the nose on representatives. -/
@[instance_reducible]
def right : AF (Q).cat (Z).cat :=
  (re b).ranked (fun j => (B j).C)

theorem right_scales : (right b B).Scales 1 :=
  (re b).ranked_scales (fun j => (B j).C)

variable {b B}

/-- Old step to combined step. -/
@[instance_reducible]
def left : AF (P).cat (Z).cat :=
  F.loft.seq (fl b B)

theorem left_scales : F.left.Scales 1 := F.loft_scales.seq_one (fl_scales b B)

/-- One row of a placement. -/
structure Flint (i : I) (X : (A i).C) where
  val : ∀ j, (B j).C
  clasp : Heart.Clasp (F.E i) X val

instance (i) (X) : Inhabited (F.Flint i X) :=
  ⟨(⟨_, Heart.Clasp.mk ((Heart.plan _ _).ok_rep (F.E i X)) (.refl _)⟩)⟩

/-- Placing an object to be compared. No bounds needed here! -/
structure Place (X : ∀ i, (A i).C) (X' : ∀ j, (B j).C) where
  row (i : I) : F.Flint i (X i)
  eq : ∀ᶠ i in U.f, ∀ᶠ j in (b.over i).f, (row i).val j = X' j

variable {F}

namespace Place

variable {X : ∀ i, (A i).C} {X' : ∀ j, (B j).C}
variable (x : F.Place X X')

theorem ok (h : (P).ok X) :
    (N).ok (fun i => (x.row i).clasp.obj) := by
  obtain ⟨c,h⟩ := h
  refine ⟨c,?_⟩
  filter_upwards [F.ae,h] with i hi h
  exact ((len _).iso (x.row i).clasp.iso).symm.le.trans ((hi.len_eq _).le.trans h)

@[instance_reducible]
def mid (h : (P).ok X) : (N).cat := (N).obj _ (x.ok h)

def up (h : (P).ok X) : IsoA (F.loft ((P).obj X h)) (x.mid h) :=
  (N).iso _ _ fun i => (x.row i).clasp.iso

include x in
theorem ok' (h : (P).ok X) : (Q).ok X' := by
  obtain ⟨c,h⟩ := (Z).ok_rep (fl b B (x.mid h))
  refine ⟨c,b.eventually_iff.mpr ?_⟩
  filter_upwards [U.eventually_bind.mp h, x.eq] with i hi he
  filter_upwards [hi,he] with j hj he
  rw [← he]
  exact hj

open Classical in
def switch {C : Ac} (A B : C) : Mor A B :=
  if h : A = B then (IsoA.ofEq h).hom else 0

omit [Serre.Available] in
@[simp] theorem switch_self {C : Ac} (A : C) : switch A A = aid A := by
  rw [switch, dite_eq_left rfl]
  rfl

omit [Serre.Available] in
theorem switch_isIso {C : Ac} {A B : C} (h : A = B) : (switch A B).IsIso := by
  subst h
  rw [switch_self]
  exact .aid _

/-- Identification, second part: the nested representative
projects to `X'` when flattened, via almost-everywhere equality. -/
def down (h : (P).ok X) :
    IsoA (fl b B (x.mid h)) (right b B ((Q).obj X' (x.ok' h))) :=
  ((Z).map_isIso _ _ (f := fun _ => switch _ _)
    (U.eventually_bind.mpr x.eq |>.mono fun _ he => switch_isIso he)).iso

/-- Identification in the combined step. -/
def iso (h : (P).ok X) :
    IsoA (F.left ((P).obj X h)) (right b B ((Q).obj X' (x.ok' h))) :=
  ((fl b B).iso (x.up h)).trans (x.down h)

end Place

end Flash
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
