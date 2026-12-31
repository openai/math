module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Rectangle
public import OAI.NumberTheory.Langlands.MatricesDab
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Central locus and wing spaces

Two successive choices in elementary intervals.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof

open Langlands
open Langlands.AG Space chain

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} (x y : Step n E)
  {A : CommAlgCat.{0} k} [PerfectRing A p]

local notation "Paths" => pair p k [x, y] [y, x]
local notation "Host" => host p k x y

section General

variable {p k} {X Y : Space k}

/-- Perfect-points test for a projective bundle of interval choices. -/
structure Param (d : Bool) (r : ℕ) (f : X ⟶ Y) (H L : Y ⟶ lat p k n)
    (M : X ⟶ lat p k n) : Prop where
  span {A : CommAlgCat.{0} k} [PerfectRing A p] (a : Y A) :
    Span d r (atL H a) (atL L a)
  step {A : CommAlgCat.{0} k} [PerfectRing A p] (a : X A) :
    Span d 1 (atL H (f.app a)) (atL M a)
  low {A : CommAlgCat.{0} k} [PerfectRing A p] (a : X A) :
    Below d (atL L (f.app a)) (atL M a)
  ext {A : CommAlgCat.{0} k} [PerfectRing A p] {a b : X A} :
    f.app a = f.app b → atL M a = atL M b → a = b
  exists_pt {A : CommAlgCat.{0} k} [PerfectRing A p] (a : Y A) (N : Lat p n A) :
    Span d 1 (atL H a) N → Below d (atL L a) N →
      ∃ b, f.app b = a ∧ atL M b = N

/-- Signed order locus. -/
def ordered (d : Bool) (P Q : X ⟶ lat p k n) : Subsp X :=
  bif d then lat.le P Q else lat.le Q P

variable {d : Bool} {P Q : X ⟶ lat p k n}

lemma ordered_mem (a : X A) :
    (ordered d P Q).mem a ↔ Below d (atL P a) (atL Q a) := by
  have h (f g : X ⟶ lat p k n) : (lat.le f g).mem a ↔ atL f a ≤ atL g a := by
    rw [← Lat.pt_le, atL, atL, lat.pt_lattice, lat.pt_lattice]
    rfl
  cases d <;> exact h _ _

variable [PerfectLocal p X]

instance : PerfectLocal p (ordered d P Q).space := by
  cases d <;> simp only [ordered, Bool.cond_false, Bool.cond_true] <;> infer_instance

lemma ordered_closed
    (h : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (a : X A),
      Commens (atL P a) (atL Q a)) : ClosedImm (ordered d P Q).ι := by
  have c : lat.Close P Q := by
    intro _ _ a
    simpa only [atL, lat.pt_lattice] using Lat.pt_commens.mpr (h a)
  cases d
  · exact c.symm.closedImm
  · exact c.closedImm

end General

variable (t : Bool)

def boundary : chain p k [x] ⟶ lat p k n :=
  input p k x y (!t) ≫ lat.shrink p k n (offset x y t)

def central : Subsp (Host t) :=
  ordered y.down (root p k x y t ≫ boundary p k x y t) (choice p k x y t)

def center := (central p k x y t).space
local notation "Center" => center p k x y

def inc : Center t ⟶ Host t := (central p k x y t).ι

def outer : Center t ⟶ chain p k [x] := inc p k x y t ≫ root p k x y t

def wing := pb (enter p k x y t) (inc p k x y t)
local notation "Wing" => wing p k x y

def showWing : Wing t ⟶ Paths := pb.fst ..
def inner : Wing t ⟶ Center t := pb.snd ..

lemma wing_pb : IsPullback (showWing p k x y t) (inner p k x y t)
    (enter p k x y t) (inc p k x y t) := pb.isPullback ..

lemma route : showWing p k x y t ≫ stem p k x y = inner p k x y t ≫ outer p k x y t := by
  rw [← enter_root p k x y t, ← Category.assoc, (wing_pb ..).w, Category.assoc]; rfl

variable {p k x y t}

instance : Mono (inc p k x y t) := by
  unfold inc center; infer_instance

instance : Mono (showWing p k x y t) := (wing_pb ..).mono_fst_of_mono

lemma boundary_at (a : chain p k [x] A) :
    atL (boundary p k x y t) a =
      shrinkBy (offset x y t) (atL (input p k x y (!t)) a) := atL_shift ..

lemma central_mem (a : Host t A) :
    (central p k x y t).mem a ↔
      Below y.down (atL (boundary p k x y t) ((root p k x y t).app a))
        (atL (choice p k x y t) a) :=
  ordered_mem _

lemma wing_range (a : Paths A) :
    a ∈ Set.range (showWing p k x y t).app ↔
      Below y.down (atL (boundary p k x y t) ((stem ..).app a)) (atL (stepOut p k x y t) a) := by
  rw [← root_enter a t, ← choice_enter, ← central_mem]
  constructor
  · rintro ⟨w, rfl⟩
    rw [(wing_pb ..).w_app]
    exact ((inner ..).app w).2
  · intro h
    obtain ⟨w, e, _⟩ := (wing_pb ..).exists_app a ⟨_, h⟩ rfl
    exact ⟨w, e⟩

lemma input_span (a : chain p k [x] A) :
    Span y.down (width x y t) (atL (input p k x y t) a) (atL (boundary p k x y t) a) := by
  rw [boundary_at]
  exact input_band _

section Fin

variable [Finite E]

lemma center_closed : ClosedImm (inc p k x y t) := by
  unfold inc center central
  refine ordered_closed ?_
  intro A _ a
  exact (input_span _).within.commens.symm.trans (host_span_rank a).within.commens

lemma wing_closed : ClosedImm (showWing p k x y t) :=
  BaseStable.base (P := ClosedImm) center_closed (wing_pb ..).flip

instance : PerfectLocal p (Center t) := by
  unfold center central; infer_instance

instance : Zariski (Center t) := center_closed.representable.relZariski.dom

instance : IsPerfect p (Center t) := PerfectLocal.isPerfect p

instance : PerfectLocal p (Wing t) := by
  unfold wing; infer_instance

omit [Finite E] in
lemma paths_zariski : Zariski Paths := by unfold pair; infer_instance

instance : Zariski (Wing t) := by
  have : Zariski Paths := paths_zariski
  unfold wing
  infer_instance

instance : IsPerfect p (Wing t) := PerfectLocal.isPerfect p

end Fin

variable (p k x y t)

def outerMid : Center t ⟶ lat p k n := inc p k x y t ≫ choice p k x y t

def innerHigh : Center t ⟶ lat p k n := outer p k x y t ≫ input p k x y (!t)

def innerLow : Center t ⟶ lat p k n :=
  outerMid p k x y t ≫ lat.shrink p k n (offset x y (!t))

def innerMid : Wing t ⟶ lat p k n := showWing p k x y t ≫ stepOut p k x y (!t)

lemma outer_eq : inner p k x y t ≫ outerMid p k x y t =
    showWing p k x y t ≫ stepOut p k x y t := by
  rw [outerMid, ← Category.assoc, ← (wing_pb ..).w, Category.assoc, enter_choice]

variable {p k x y t}

lemma outer_low (a : Center t A) :
    Below y.down (shrinkBy (offset x y t) (atL (innerHigh p k x y t) a))
      (atL (outerMid p k x y t) a) := by
  have c := (central_mem _).mp a.2
  rw [boundary_at] at c
  exact c

variable (hy : y.rank = 1)
include hy

lemma outer_param :
    Param y.down (width x y t) (outer p k x y t)
      (input p k x y t) (boundary p k x y t) (outerMid p k x y t) where
  span := input_span
  step a := host_span hy ((inc ..).app a)
  low a := (central_mem _).mp a.2
  ext e h := (Space.mono_iff_injective (inc ..)).mp inferInstance _ (host_ext e h)
  exists_pt b N m c := by
    obtain ⟨a, rfl, rfl⟩ := host_exists hy _ _ m
    exact ⟨⟨a, (central_mem a).mpr c⟩, rfl, rfl⟩

lemma inner_param :
    Param y.down (width x y (!t) + 1) (inner p k x y t)
      (innerHigh p k x y t) (innerLow p k x y t) (innerMid p k x y t) where
  span a := by
    rw [innerLow, atL_shift]
    exact (input_band _).window ((outer_param hy).step a) (outer_low a)
  step a := by
    rw [innerHigh, atL_comp, ← comp_app, ← route, comp_app]
    exact out_span hy _
  low a := by
    rw [innerLow, atL_shift, ← atL_comp, outer_eq]
    exact (out_band (t := t) ((showWing ..).app a)).swap.below
  ext e h := by
    refine (Space.mono_iff_injective (showWing ..)).mp inferInstance _ (paths_ext (t := t) ?_ h)
    rw [(wing_pb ..).w_app, (wing_pb ..).w_app, e]
  exists_pt a N m c := by
    rw [innerLow, atL_shift] at c
    have b := (input_band _).close ((outer_param hy).step a) (outer_low a) m c
    obtain ⟨z, e, rfl⟩ := paths_exists hy ((inc ..).app a) N m b
    obtain ⟨w, rfl, rfl⟩ := (wing_pb ..).exists_app z a e
    exact ⟨w, rfl, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
