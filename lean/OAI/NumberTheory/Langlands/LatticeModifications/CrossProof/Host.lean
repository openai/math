module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Band
public import OAI.NumberTheory.Langlands.LatticeModifications.Panel
public import OAI.NumberTheory.Langlands.LatticeModifications.PaneSides
public import OAI.NumberTheory.Langlands.LatticeModifications.IncSpace

/-! # Host spaces: an x-step and an incident y-step -/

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

/-- Shared base, remembers the first x. -/
def stem : Paths ⟶ chain p k [x] :=
  pair.fst .. ≫ left p k [x] [y]

/-- y-factor lattice, input to the y-step. -/
def input (t : Bool) : chain p k [x] ⟶ lat p k n :=
  slot p k x t ≫ pi.π _ y.factor

def arrival : chain p k [y] ⟶ lat p k n :=
  tgt .. ≫ pi.π _ y.factor

/-- Space for attaching a y-step on side t. -/
def host : Bool → Space k
  | false => chain p k [x, y]
  | true => pb (src p k [x]) (src p k [y])

local notation "Host" => host p k x y

def root : (t : Bool) → Host t ⟶ chain p k [x]
  | false => left p k [x] [y]
  | true => pb.fst ..

def leaf : (t : Bool) → Host t ⟶ chain p k [y]
  | false => right p k [x] [y]
  | true => pb.snd ..

lemma host_pb (t : Bool) :
    IsPullback (root p k x y t) (leaf p k x y t) (slot p k x t) (src ..) := by
  cases t
  · exact chain.isPullback p k [x] [y]
  · exact pb.isPullback ..

lemma stem_slot (t : Bool) :
    stem p k x y ≫ slot p k x t = pair.side p k x y t ≫ src .. := by
  cases t
  · rfl
  · exact pair.bridge_src.symm

def enter : (t : Bool) → Paths ⟶ Host t
  | false => pair.fst ..
  | true => pb.lift (stem ..) (pair.side p k x y true) (stem_slot p k x y true)

lemma enter_root (t : Bool) : enter p k x y t ≫ root p k x y t = stem p k x y := by
  cases t <;> rfl

lemma enter_leaf (t : Bool) : enter p k x y t ≫ leaf p k x y t = pair.side p k x y t := by
  cases t <;> rfl

def choice (t : Bool) : Host t ⟶ lat p k n := leaf p k x y t ≫ arrival p k y

def stepOut (t : Bool) : Paths ⟶ lat p k n := pair.side p k x y t ≫ arrival p k y

lemma enter_choice (t : Bool) : enter p k x y t ≫ choice p k x y t = stepOut p k x y t := by
  rw [choice, ← Category.assoc, enter_leaf]
  rfl

variable {p k x y} {t : Bool} {X Y : Space k}

def atL (f : X ⟶ lat p k n) (a : X A) : Lat p n A :=
  lat.lattice (f.app a)

lemma atL_comp (f : Y ⟶ X) (g : X ⟶ lat p k n) (a : Y A) :
    atL (f ≫ g) a = atL g (f.app a) := rfl

lemma atL_shift (f : X ⟶ lat p k n) (i : ℤ) (a : X A) :
    atL (f ≫ lat.shrink p k n i) a = shrinkBy i (atL f a) := by
  apply Lat.pt_bijective.injective
  unfold atL
  rw [lat.pt_lattice, Lat.shrinkHom_pt.shrink, lat.pt_lattice]
  rfl

lemma edge_pp (a : chain p k [x] A) :
    Lats.Edge x (latSpace.lattices a.src) (latSpace.lattices a.tgt) := by
  rw [← Lats.pt_edge, latSpace.pt_lattices, latSpace.pt_lattices]
  exact a.edge_single

omit [PerfectRing A p] in
lemma step_ext {a b : chain p k [x] A} (s : a.src = b.src) (t : a.tgt = b.tgt) :
    a = b := by
  rw [a.eq_single, b.eq_single]
  congr

lemma arrival_ext {a b : chain p k [y] A} (s : a.src = b.src)
    (e : atL (arrival p k y) a = atL (arrival p k y) b) : a = b := by
  refine step_ext s (funext (fun i => ?_))
  by_cases h : i = y.factor
  · subst i
    calc
      _ = (atL (arrival p k y) a).pt := (lat.pt_lattice _).symm
      _ = _ := e ▸ lat.pt_lattice _
  · rw [← a.edge_single.inactive i h, ← b.edge_single.inactive i h, s]

lemma arrival_exists (s : latSpace p k n E A) (M : Lat p n A)
    (h : Span y.down y.rank (lat.lattice (s y.factor)) M) :
    ∃ a : chain p k [y] A, a.src = s ∧ atL (arrival p k y) a = M := by
  classical
  let w := latSpace.lattices s
  let w' := Function.update w y.factor M
  have m : w' y.factor = M := Function.update_self ..
  have e : Lats.Edge y w w' := edge_test.mpr
    ⟨by rw [m]; exact h, fun _ hi => (Function.update_of_ne hi ..).symm⟩
  refine ⟨Path.single _ _ _ e.pt, latSpace.pt_lattices _, ?_⟩
  exact (lat.lattice_pt _).trans m

lemma host_ext {a b : Host t A}
    (hr : (root p k x y t).app a = (root p k x y t).app b)
    (hc : atL (choice p k x y t) a = atL (choice p k x y t) b) : a = b := by
  have q := host_pb p k x y t
  refine q.app_ext hr (arrival_ext ?_ hc)
  exact (q.w_app a).symm.trans (by rw [hr, q.w_app]; rfl)

lemma input_band (b : chain p k [x] A) :
    Band x y t (atL (input p k x y t) b) (atL (input p k x y (!t)) b) := by
  have h : Band x y true (atL (input p k x y true) b) (atL (input p k x y false) b) :=
    band_true.mpr (edge_factors.mp (edge_pp b) y.factor)
  cases t
  · exact h.swap
  · exact h

instance [Finite E] : Zariski (Host t) := by
  cases t <;> unfold host <;> infer_instance

instance [Finite E] : PerfectLocal p (Host t) := by
  cases t <;> unfold host <;> infer_instance

instance [Finite E] : IsPerfect p (Host t) := PerfectLocal.isPerfect p

lemma host_span_rank (a : Host t A) :
    Span y.down y.rank (atL (input p k x y t) ((root p k x y t).app a))
      (atL (choice p k x y t) a) := by
  rw [input, atL_comp, (host_pb ..).w_app]
  exact (edge_test.mp (edge_pp _)).1

variable (hy : y.rank = 1)
include hy

lemma host_span (a : Host t A) :
    Span y.down 1 (atL (input p k x y t) ((root p k x y t).app a))
      (atL (choice p k x y t) a) := hy ▸ host_span_rank _

lemma host_exists (b : chain p k [x] A) (M : Lat p n A)
    (m : Span y.down 1 (atL (input p k x y t) b) M) :
    ∃ a : Host t A, (root p k x y t).app a = b ∧ atL (choice p k x y t) a = M := by
  rw [← hy] at m
  obtain ⟨l, e, rfl⟩ := arrival_exists (y := y) ((slot p k x t).app b) M m
  obtain ⟨a, rfl, rfl⟩ := (host_pb ..).exists_app b l e.symm
  exact ⟨a, rfl, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
