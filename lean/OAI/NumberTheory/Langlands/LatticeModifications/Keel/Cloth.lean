module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Hinge
public import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Interval realizations for the hinge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel

open scoped Ac

variable {C : Ac} [Abel C] {X A Y B D : C}

/-- Realization of the interval [lo,hi] on X with value A. -/
structure Cloth (X A : C) where
  hi : Sb X
  lo : Sb X
  le : lo ≤ hi
  showAt : Mor hi.obj A
  onto : showAt.Epic
  ker : showAt.ker = hi.incl.pull lo

namespace Cloth

variable (c : Cloth X A)

def Reads (x : El X) (a : El A) : Prop :=
  ∃ z : El c.hi.obj, c.hi.incl z = x ∧ c.showAt z = a

theorem reads (z : El c.hi.obj) : c.Reads (c.hi.incl z) (c.showAt z) :=
  ⟨z,rfl,rfl⟩

theorem reads_iff (z : El c.hi.obj) (a : El A) :
    c.Reads (c.hi.incl z) a ↔ c.showAt z = a := by
  constructor
  · rintro ⟨w,h,rfl⟩
    cases c.hi.incl_monic h
    rfl
  · rintro rfl; exact c.reads _

theorem reads_exists (a : El A) : ∃ x, c.Reads x a := by
  obtain ⟨z,rfl⟩ := c.onto a
  exact ⟨_, c.reads _⟩

theorem reads_mem {x} (h : x ∈ c.hi) : ∃ a, c.Reads x a := by
  obtain ⟨z,rfl⟩ := Sb.mem_iff.mp h
  exact ⟨_, c.reads _⟩

theorem reads_exists_sub (U : Sb X) (span : c.hi ≤ U ⊔ c.lo)
    (a : El A) : ∃ u ∈ U, c.Reads u a := by
  obtain ⟨z,rfl⟩ := c.onto a
  obtain ⟨u,hu,v,hv,e⟩ := Sb.mem_sup.mp <| span (c.hi.incl_mem z)
  obtain ⟨w,rfl⟩ := Sb.mem_iff.mp (c.le hv)
  refine ⟨_,hu,z-w, ?_,?_⟩
  · rw [Mor.map_sub, ← e, add_sub_cancel_right]
  · have : w ∈ c.showAt.ker := c.ker.symm ▸ hv
    rw [Mor.map_sub, Mor.mem_ker.mp this, sub_zero]

variable (d : Cloth Y B)

/-- g represents f on values. -/
def Via (f : Mor X Y) (g : Mor A B) : Prop :=
  ∀ ⦃x a⦄, c.Reads x a → d.Reads (f x) (g a)

variable {c d} {x : El X} {a a' : El A}

theorem Reads.unique (h : c.Reads x a) (h' : c.Reads x a') : a = a' := by
  rcases h with ⟨z,rfl,rfl⟩
  exact (c.reads_iff ..).mp h'

theorem Reads.mem (h : c.Reads x a) : x ∈ c.hi := by
  rcases h with ⟨z,rfl,rfl⟩
  exact c.hi.incl_mem _

theorem onSub {c : Cloth X A} {d : Cloth X D} (U : Sb X)
    (uc : U ≤ c.hi) (ud : U ≤ d.hi) (span : c.hi ≤ U ⊔ c.lo)
    (emb : U ⊓ c.lo ≤ d.lo) :
    ∃ g : Mor A D, ∀ ⦃x a⦄, x ∈ U → c.Reads x a → d.Reads x (g a) := by
  let h := Sb.ofLE uc ≫ₐ c.showAt
  let k := Sb.ofLE ud ≫ₐ d.showAt
  have onto : h.Epic := by
    intro a
    obtain ⟨u,hu,b⟩ := c.reads_exists_sub U span a
    obtain ⟨t,rfl⟩ := Sb.mem_iff.mp hu
    refine ⟨t, ?_⟩
    rw [Mor.seq_apply, ← c.reads_iff, ← Mor.seq_apply, Sb.ofLE_incl]
    exact b
  have le : h.ker ≤ k.ker := by
    intro z
    simp only [h,k,Mor.mem_ker,Mor.seq_apply]
    rw [← Mor.mem_ker, ← Mor.mem_ker, c.ker, d.ker,
      Mor.mem_pull, Mor.mem_pull, ← Mor.seq_apply, ← Mor.seq_apply,
      Sb.ofLE_incl, Sb.ofLE_incl]
    exact fun h => emb ⟨U.incl_mem _,h⟩
  obtain ⟨g,e⟩ := onto.exists_desc k le
  refine ⟨g,?_⟩
  intro x a hu b
  obtain ⟨t,rfl⟩ := Sb.mem_iff.mp hu
  rw [← Sb.ofLE_incl uc, Mor.seq_apply, c.reads_iff] at b
  rw [← Sb.ofLE_incl ud, Mor.seq_apply, d.reads_iff, ← b]
  simpa [h,k] using (Mor.congr e t).symm

end Cloth

open Cloth

variable {c : Cloth X A} {d : Cloth X B} {U : Sb X}

/-- Retraction for a pair of cloths, acting precisely on claims. -/
structure Fold (c : Cloth X A) (d : Cloth X B) (U : Sb X) where
  hinge : Hinge c.hi c.lo d.hi d.lo U
  i : Mor A B
  p : Mor B A
  enters ⦃x a⦄ : x ∈ U → c.Reads x a → d.Reads x (i a)
  leaves ⦃x b⦄ : d.Reads x b → c.Reads x (p b)

namespace Fold

theorem available (h : Hinge c.hi c.lo d.hi d.lo U) : Nonempty (Fold c d U) := by
  obtain ⟨i,hi⟩ := onSub U (h.section_le.trans h.hi) h.section_le h.span h.embed
  obtain ⟨p,hp⟩ := onSub d.hi le_rfl h.hi le_sup_left (inf_le_right.trans h.lo)
  exact ⟨⟨h, i, p, hi, fun {_ _} a => hp a.mem a⟩⟩

theorem retract (s : Fold c d U) : s.i ≫ₐ s.p = aid A := by
  refine Mor.ext fun a => ?_
  obtain ⟨x,h,r⟩ := c.reads_exists_sub U s.hinge.span a
  simpa using (s.leaves (s.enters h r)).unique r

theorem step {d' : Cloth X D} {V} (s : Fold c d U) (t : Fold c d' V)
    (h : d.hi ≤ V) {g : Mor B D} (a : d.Via d' (aid X) g) :
    g = s.p ≫ₐ t.i := by
  refine Mor.ext fun b => ?_
  obtain ⟨x,r⟩ := d.reads_exists b
  have r' : d'.Reads x (g b) := by simpa using a r
  simpa using r'.unique (t.enters (h r.mem) (s.leaves r))

variable {A' B' : C} {c' : Cloth Y A'} {d' : Cloth Y B'}
  {f : Mor X Y} {g : Mor A A'} {k : Mor B B'} {V : Sb Y}
  (s : Fold c d U) (t : Fold c' d' V)

theorem i_sq (a : c.Via c' f g) (b : d.Via d' f k) (v : f.Sends U V) :
    g ≫ₐ t.i = s.i ≫ₐ k := by
  refine Mor.ext fun e => ?_
  obtain ⟨x,h,r⟩ := c.reads_exists_sub U s.hinge.span e
  simpa using (t.enters (v h) (a r)).unique (b (s.enters h r))

theorem p_sq (a : c.Via c' f g) (b : d.Via d' f k) :
    k ≫ₐ t.p = s.p ≫ₐ g := by
  refine Mor.ext fun e => ?_
  obtain ⟨x,r⟩ := d.reads_exists e
  simpa using (t.leaves (b r)).unique (a (s.leaves r))

end Fold

end OAI.NumberTheory.Langlands.LatticeModifications.Keel
