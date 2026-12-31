module

import OAI.NumberTheory.Langlands.SbFactor
public import OAI.NumberTheory.Langlands.OC.Input.Balance
public import OAI.NumberTheory.Langlands.OC.Nest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.OC.MatBasic

/-!
# Karoubi extension to arbitrary spaces

First render arbitrary matrices in an idempotent-compatible fashion,
still between Syntax targets; then split these idempotents integrally.
We have a syntax-host at each space, witnessing the split.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


namespace Input

open Arith

variable {s : Scale} {F : LField} {R : Arith}
variable (d : Input s F R)
variable {X Y Z W : Space s} {A B C D : R.Bundle} {M N : Mat X Y F}

section
variable (x : Nest F X) (y : Nest F Y) (z : Nest F Z) (w : Nest F W)

def box (M : Mat X Y F) := d.frac x.target y.target (x.pack y M)

variable [AdeleBoxBound]

lemma box_seq {N : Mat Y Z F} (h : M.Admissible) (k : N.Admissible) :
    d.box x z (M.seq N) = d.box x y M ≫ₐ d.box y z N := by
  unfold box
  rw [← d.frac_seq (x.pack_admissible y h) (y.pack_admissible z k)]
  exact (d.frac_congr ((x.pack_admissible y h).seq (y.pack_admissible z k))
    (x.pack_seq y z M N)).symm

lemma box_tensor {N : Mat Z W F} (h : M.Admissible) (k : N.Admissible) :
    d.box (x.pair z) (y.pair w) (M.tensor N) = d.box x y M ⊗ₐ d.box z w N := by
  rw [box, Nest.pack_tensor]
  exact d.frac_tensor (x.pack_admissible y h) (z.pack_admissible w k)

lemma box_proj (h : M.Admissible) :
    d.box x y M ≫ₐ d.box y y (.id _) = d.box x y M := by
  rw [← d.box_seq _ _ _ h (Mat.budget_id ..).admissible, Mat.seq_id]

end

structure Host (X : Space s) (A : R.Bundle) where
  nest : Nest F X
  incl : Mor A.gen (d.obj nest.target).gen
  proj : Mor (d.obj nest.target).gen A.gen
  ii : A.Integral (d.obj nest.target) incl
  ip : (d.obj nest.target).Integral A proj
  split : incl ≫ₐ proj = aid _
  proj_incl : proj ≫ₐ incl = d.box nest nest (.id _)

private lemma split_idem {f : Mor A.gen A.gen}
    (h : A.Neutral) (k : A.Integral A f) (e : f ≫ₐ f = f) :
    ∃ (B : R.Bundle) (i : Mor B.gen A.gen) (p : Mor A.gen B.gen), B.Neutral ∧
      B.Integral A i ∧ A.Integral B p ∧ i ≫ₐ p = aid _ ∧ p ≫ₐ i = f := by
  obtain ⟨a,rfl⟩ := k
  rw [← Bundle.map_seq, Bundle.map_inj] at e
  have n := h.obj.range h.obj a
  let := n.isBundle
  let B := Bundle.of a.range.obj
  have t : a.range.incl ≫ₐ a.factor = aid _ := by
    apply a.factor_epic.cancel.mp
    apply a.range.incl_monic.cancel.mp
    rw [← Mor.seq_assoc, a.factor_incl, Mor.seq_aid, Mor.seq_assoc, a.factor_incl, e]
  refine ⟨B, B.map A a.range.incl, A.map B a.factor, Bundle.neutral_iff.mpr n,
    ⟨_,rfl⟩, ⟨_,rfl⟩, ?_, ?_⟩
  · rw [← Bundle.map_seq, t]
    exact B.map_aid
  · rw [← Bundle.map_seq, a.factor_incl]

lemma exists_host [AdeleBoxBound] [R.NeutralTensor] (X : Space s) :
    ∃ A : R.Bundle, A.Neutral ∧ Nonempty (d.Host X A) := by
  obtain ⟨x⟩ := Nest.exists_nest F X
  have b := d.share_budget (x.pack_budget x (Mat.budget_id ..))
  rw [share_zero, Bundle.budget_zero] at b
  obtain ⟨A,i,p,n,ii,ip,sp,pi⟩ := split_idem (d.neutral_obj _) b
    (d.box_proj x x (Mat.budget_id ..).admissible)
  exact ⟨A,n,x,i,p,ii,ip,sp,pi⟩

namespace Host

def pure (T : Syntax) : d.Host (T.space s) (d.obj T) where
  nest := .pure s F T
  incl := aid _
  proj := aid _
  ii := Bundle.integral_aid _
  ip := Bundle.integral_aid _
  split := Mor.aid_seq _
  proj_incl := by
    change aid _ ≫ₐ aid _ =
      d.frac T T ((Mat.id (T.space s)).seq ((Mat.id _).seq (Mat.id _)))
    rw [Mor.aid_seq, Mat.seq_id, Mat.seq_id, frac_id]

variable {d} (x : d.Host X A) (y : d.Host Y B) (z : d.Host Z C) (w : d.Host W D)

def read (M : Mat X Y F) := x.incl ≫ₐ d.box x.nest y.nest M ≫ₐ y.proj

variable [AdeleBoxBound]

def pair : d.Host (X.tensor Y) (A.tensor B) where
  nest := x.nest.pair y.nest
  incl := x.incl ⊗ₐ y.incl
  proj := x.proj ⊗ₐ y.proj
  ii := x.ii.tensor y.ii
  ip := x.ip.tensor y.ip
  split := by
    change (x.incl ⊗ₐ y.incl) ≫ₐ (x.proj ⊗ₐ y.proj) = aid (A.gen ⊗ₒ B.gen)
    rw [← tMap_seq, x.split, y.split, tMap_aid]
  proj_incl := by
    change (x.proj ⊗ₐ y.proj) ≫ₐ (x.incl ⊗ₐ y.incl) = _
    rw [← tMap_seq, x.proj_incl, y.proj_incl]
    symm
    rw [← Mat.id_tensor]
    exact d.box_tensor _ _ _ _
      (Mat.budget_id ..).admissible (Mat.budget_id ..).admissible

lemma budget [R.NeutralTensor] {m} (h : M.Budget m) :
    A.Budget B (x.read y M) (d.share m) := by
  have p := d.share_budget (x.nest.pack_budget y.nest h)
  simpa only [add_zero, zero_add] using! x.ii.budget.seq (p.seq y.ip.budget)

omit [AdeleBoxBound] in
lemma id : x.read x (.id _) = aid _ := by
  rw [read, ← x.proj_incl, Mor.seq_assoc x.proj, x.split, Mor.seq_aid, x.split]

lemma congr (h : M.Admissible) (eq : ∀ᶠ i in s.U, M i = N i) :
    x.read y M = x.read y N := by
  unfold read box
  rw [d.frac_congr (x.nest.pack_admissible y.nest h) (x.nest.pack_congr y.nest eq)]

lemma add (h : M.Admissible) (k : N.Admissible) :
    x.read y (M+N) = x.read y M + x.read y N := by
  unfold read box
  rw [Nest.pack_add, d.frac_add (x.nest.pack_admissible y.nest h)
    (x.nest.pack_admissible y.nest k), Mor.add_seq, Mor.seq_add]

lemma read_incl (h : M.Admissible) :
    x.read y M ≫ₐ y.incl = x.incl ≫ₐ d.box x.nest y.nest M := by
  rw [read, Mor.seq_assoc, Mor.seq_assoc, y.proj_incl, d.box_proj _ _ h]

lemma seq {N : Mat Y Z F} (h : M.Admissible) (k : N.Admissible) :
    x.read z (M.seq N) = x.read y M ≫ₐ y.read z N := by
  rw [read, d.box_seq _ y.nest _ h k, show y.read z N =
    y.incl ≫ₐ d.box y.nest z.nest N ≫ₐ z.proj from rfl, ← Mor.seq_assoc (x.read y M),
    read_incl _ _ h, Mor.seq_assoc, Mor.seq_assoc]

lemma tensor {N : Mat Z W F} (h : M.Admissible) (k : N.Admissible) :
    (x.pair z).read (y.pair w) (M.tensor N) = x.read y M ⊗ₐ z.read w N := by
  unfold read
  rw [tMap_seq, tMap_seq]
  exact congrArg (fun f ↦ (x.incl ⊗ₐ z.incl) ≫ₐ f ≫ₐ (y.proj ⊗ₐ w.proj))
    (d.box_tensor _ _ _ _ h k)

lemma square {N : Mat x.nest.big y.nest.big F} (k : N.Integral)
    (sq : x.nest.incl.seq N = M.seq y.nest.incl) {f : Mor A.gen B.gen}
    (sf : x.incl ≫ₐ d.map x.nest.target y.nest.target N = f ≫ₐ y.incl) :
    x.read y M = f := by
  have e : d.box x.nest y.nest M =
      (x.proj ≫ₐ x.incl) ≫ₐ d.map x.nest.target y.nest.target N := by
    rw [x.proj_incl, box, box, x.nest.pack_square y.nest sq,
      d.frac_seq (x.nest.pack_admissible _ (Mat.budget_id ..).admissible) k.admissible,
      d.agree k]
  rw [read, e, ← Mor.seq_assoc x.incl, Mor.seq_assoc x.proj,
    ← Mor.seq_assoc x.incl, x.split, Mor.aid_seq, sf, Mor.seq_assoc, y.split, Mor.seq_aid]

lemma braid :
    (x.pair y).read (y.pair x) (.braid _ _) = (tBraid A.gen B.gen).hom := by
  refine square _ _ (Mat.under_braid F x.nest.big y.nest.big).integral
    (Mat.braid_nat x.nest.incl y.nest.incl) ?_
  exact (Mor.pre (x.incl ⊗ₐ y.incl) (d.law.braid _ _)).trans
    (tBraid_nat x.incl y.incl)

lemma assoc :
    ((x.pair y).pair z).read (x.pair (y.pair z)) (.assoc _ _ _) =
    (tAssoc A.gen B.gen C.gen).hom := by
  refine square _ _ (Mat.under_assoc F x.nest.big y.nest.big z.nest.big).integral
    (Mat.assoc_nat x.nest.incl y.nest.incl z.nest.incl) ?_
  exact (Mor.pre ((x.incl ⊗ₐ y.incl) ⊗ₐ z.incl)
    (d.law.assoc x.nest.target y.nest.target z.nest.target)).trans
    (tAssoc_nat x.incl y.incl z.incl)

lemma lUnit :
    ((pure d .unit).pair x).read x (.lUnit X) = (tLUnit A.gen).hom := by
  refine square _ _ (Mat.under_lUnit F x.nest.big).integral (Mat.lUnit_nat _) ?_
  exact (Mor.pre (aid _ ⊗ₐ x.incl) (d.law.lUnit x.nest.target)).trans (tLUnit_nat x.incl)

lemma rUnit :
    (x.pair (pure d .unit)).read x (.rUnit X) = (tRUnit A.gen).hom := by
  refine square _ _ (Mat.under_rUnit F x.nest.big).integral (Mat.rUnit_nat _) ?_
  exact (Mor.pre (x.incl ⊗ₐ aid _) (d.law.rUnit x.nest.target)).trans (tRUnit_nat x.incl)

/-- Comparison is an integral iso by `budget` applied to identity. -/
def iso (z : d.Host X C) : IsoA A.gen C.gen where
  hom := x.read z (.id _)
  inv := z.read x (.id _)
  hom_inv := by
    rw [← seq _ _ _ (Mat.budget_id ..).admissible (Mat.budget_id ..).admissible, Mat.id_seq, id]
  inv_hom := by
    rw [← seq _ _ _ (Mat.budget_id ..).admissible (Mat.budget_id ..).admissible, Mat.id_seq, id]

omit [AdeleBoxBound] in
lemma read_pure (d : Input s F R) (A B : Syntax) (M) :
    (pure d A).read (pure d B) M = d.frac A B M := by
  change aid _ ≫ₐ d.frac A B ((Mat.id (A.space s)).seq (M.seq (.id (B.space s)))) ≫ₐ aid _ = _
  rw [Mat.id_seq, Mat.seq_id, Mor.seq_aid, Mor.aid_seq]

end Host
end Input
end OAI.NumberTheory.Langlands.OC
