module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Host

/-! # Rectangular criterion on pair points -/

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

variable {p k x y} {t : Bool}

omit [PerfectRing A p] in
private lemma two_hosts {a b : Paths A}
    (h : ∀ t, (enter p k x y t).app a = (enter p k x y t).app b) :
    a = b := by
  have ef : (pair.fst ..).app a = (pair.fst ..).app b := h false
  refine (pair.isPullback ..).app_ext ef ?_
  have el : (left p k [y] [x]).app ((pair.snd ..).app a) =
      (left p k [y] [x]).app ((pair.snd ..).app b) := congrArg (leaf p k x y true).app (h true)
  refine (chain.isPullback ..).app_ext el (step_ext ?_ ?_)
  · exact congrArg Path.tgt el
  · have et (z : Paths A) : ((pair.fst ..).app z).tgt = ((pair.snd ..).app z).tgt :=
      congrArg (·.app z) pair.condition_tgt
    exact (et a).symm.trans (by rw [ef, et]; rfl)

omit [PerfectRing A p] in
lemma root_enter (a : Paths A) (t : Bool) :
    (root p k x y t).app ((enter p k x y t).app a) = (stem ..).app a := by
  rw [← comp_app, enter_root]

lemma choice_enter (a : Paths A) (t : Bool) :
    atL (choice p k x y t) ((enter p k x y t).app a) = atL (stepOut p k x y t) a := by
  rw [← atL_comp, enter_choice]

lemma paths_ext {a b : Paths A}
    (e : (enter p k x y t).app a = (enter p k x y t).app b)
    (n : atL (stepOut p k x y (!t)) a = atL (stepOut p k x y (!t)) b) : a = b := by
  apply two_hosts
  intro u
  rcases show u = t ∨ u = (!t) by cases u <;> cases t <;> simp with rfl|rfl
  · exact e
  · apply host_ext
    · rw [root_enter, root_enter, ← root_enter a t, e, root_enter]
    · rwa [choice_enter, choice_enter]

lemma out_band (a : Paths A) :
    Band x y t (atL (stepOut p k x y t) a) (atL (stepOut p k x y (!t)) a) := by
  let w (t : Bool) := latSpace.lattices ((pair.side p k x y t).app a).tgt
  have e : Lats.Edge x (w true) (w false) := by
    unfold w
    rw [← Lats.pt_edge, latSpace.pt_lattices, latSpace.pt_lattices]
    exact pair.bridge false a
  have b := (band_true (y := y)).mpr (edge_factors.mp e y.factor)
  cases t
  · exact b.swap
  · exact b

lemma out_span (hy : y.rank = 1) (a : Paths A) :
    Span y.down 1 (atL (input p k x y t) ((stem ..).app a))
      (atL (stepOut p k x y t) a) := by
  rw [← root_enter a t, ← choice_enter]
  exact host_span hy _

private lemma combine_true (u : Host true A) (v : Host false A)
    (e : (root p k x y true).app u = (root p k x y false).app v)
    (b : Band x y true (atL (choice p k x y true) u) (atL (choice p k x y false) v)) :
    ∃ a : Paths A, (enter p k x y true).app a = u ∧ (enter p k x y false).app a = v := by
  let f := (root p k x y false).app v
  let l := (leaf p k x y true).app u
  let m := (leaf p k x y false).app v
  have s : f.src = l.src := by
    have r := (host_pb ..).w_app u
    rw [e] at r
    exact r
  have arrive : latSpace.Edge x l.tgt m.tgt := by
    rw [← latSpace.pt_lattices l.tgt, ← latSpace.pt_lattices m.tgt,
      Lats.pt_edge, edge_factors]
    intro i
    by_cases hi : i = y.factor
    · subst i; exact band_true.mp b
    rw [← (edge_pp l).inactive i hi, ← (edge_pp m).inactive i hi, ← s]
    exact edge_factors.mp (edge_pp f) i
  let endPath : chain p k [x] A := Path.single _ _ _ arrive
  obtain ⟨z, left_z, right_z⟩ := (chain.isPullback p k [y] [x]).exists_app l endPath rfl
  have src_eq : l.src = z.src := congrArg Path.src left_z.symm
  have tgt_eq : m.tgt = z.tgt := congrArg Path.tgt right_z.symm
  obtain ⟨a, ha, ha'⟩ := (pair.isPullback ..).exists_app (X := chain p k [x, y]) v z
    (Prod.ext (s.trans src_eq) tgt_eq)
  refine ⟨a, (host_pb ..).app_ext ?_ ?_, ha⟩
  · rw [root_enter, e]
    exact congrArg (root p k x y false).app ha
  · exact (congrArg (left p k [y] [x]).app ha').trans left_z

private lemma combine (u : Host t A) (v : Host (!t) A)
    (e : (root p k x y t).app u = (root p k x y (!t)).app v)
    (b : Band x y t (atL (choice p k x y t) u) (atL (choice p k x y (!t)) v)) :
    ∃ a : Paths A, (enter p k x y t).app a = u ∧ (enter p k x y (!t)).app a = v := by
  cases t
  · obtain ⟨a, h, h'⟩ := combine_true v u e.symm b.swap
    exact ⟨a, h', h⟩
  · exact combine_true u v e b

lemma paths_exists (hy : y.rank = 1) (u : Host t A) (N : Lat p n A)
    (s : Span y.down 1
      (atL (input p k x y (!t)) ((root p k x y t).app u)) N)
    (b : Band x y t (atL (choice p k x y t) u) N) :
    ∃ a : Paths A, (enter p k x y t).app a = u ∧ atL (stepOut p k x y (!t)) a = N := by
  obtain ⟨v, e, rfl⟩ := host_exists hy _ _ s
  obtain ⟨a, rfl, rfl⟩ := combine u v e.symm b
  exact ⟨a, rfl, (choice_enter ..).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
