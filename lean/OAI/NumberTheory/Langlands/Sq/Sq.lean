module

public import OAI.NumberTheory.Langlands.AbelSb

/-!
# Subquotient relations

`q : Sq X Y` is a partial surjection from X onto Y, identifying Y as a subquotient of X.
* `q.rel : Sb (bip X Y)` relation, `q.has x y` for elements
* `q.push`, `q.pull` subobject image/preimage
* `q.hi : Sb X` domain, `q.lo : Sb X` kernel
* `q.seq r`, `q.prod r` operations
* `Sq.refl X`, `Sq.span i p hi hp` via mono i + epi p

Additional API (`q.proj : Mor q.hi.obj Y`, canonical presentation of an interval, etc.)
in other files.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {C : Ac} [Abel C] {X Y Z W : C}

/-- Subquotient relation, i.e. partial surjection. -/
structure Sq (X Y : C) where
  rel : Sb (bip X Y)
  single : ∀ {x y y'}, bip.pair x y ∈ rel → bip.pair x y' ∈ rel → y = y'
  onto : ∀ y, ∃ x, bip.pair x y ∈ rel

namespace Sq

variable (q : Sq X Y)

/-- Predicate on elements. -/
def has (x : El X) (y : El Y) : Prop := bip.pair x y ∈ q.rel

theorem uniq {x y y'} (h : q.has x y) (h' : q.has x y') : y = y' :=
  q.single h h'

theorem exists_has (y) : ∃ x, q.has x y := q.onto y

@[simp] theorem mem_rel {p} : p ∈ q.rel ↔ q.has (bip.fst.act p) (bip.snd.act p) := by
  simp only [has, bip.pair_eta]

@[ext] theorem ext {q q' : Sq X Y} (h : ∀ x y, q.has x y ↔ q'.has x y) : q = q' := by
  have : q.rel = q'.rel := Sb.ext fun p => by rw [mem_rel, h, ← mem_rel]
  cases q; cases q'; cases this; rfl

/-- Image along a partial surjection (intersect domain, then project). -/
def push (U : Sb X) : Sb Y :=
  bip.snd.push (bip.fst.pull U ⊓ q.rel)

/-- Preimage along a partial surjection. -/
def pull (V : Sb Y) : Sb X :=
  bip.fst.push (bip.snd.pull V ⊓ q.rel)

theorem mem_push {y} {U : Sb X} : y ∈ q.push U ↔ ∃ x ∈ U, q.has x y := by
  simp only [push, Mor.mem_push, Sb.mem_inf, Mor.mem_pull, mem_rel]
  constructor
  · rintro ⟨p, ⟨h, h'⟩, rfl⟩
    exact ⟨_, h, h'⟩
  · rintro ⟨x, h, h'⟩
    exact ⟨bip.pair x y, by simp [h, h']⟩

theorem mem_pull {x} {V : Sb Y} : x ∈ q.pull V ↔ ∃ y ∈ V, q.has x y := by
  simp only [pull, Mor.mem_push, Sb.mem_inf, Mor.mem_pull, mem_rel]
  constructor
  · rintro ⟨p, ⟨h, h'⟩, rfl⟩
    exact ⟨_, h, h'⟩
  · rintro ⟨y, h, h'⟩
    exact ⟨bip.pair x y, by simp [h, h']⟩

/-- Domain of the relation. -/
def hi : Sb X := q.pull ⊤

/-- Kernel of the relation. -/
def lo : Sb X := q.pull ⊥

@[simp] theorem pull_top : q.pull ⊤ = q.hi := rfl
@[simp] theorem pull_bot : q.pull ⊥ = q.lo := rfl

theorem mem_hi {x} : x ∈ q.hi ↔ ∃ y, q.has x y := by
  unfold hi; rw [mem_pull]; simp

theorem mem_lo {x} : x ∈ q.lo ↔ q.has x 0 := by
  unfold lo; rw [mem_pull]; simp

/-- Subquotient relation via mono, epi. -/
def span (i : Mor X Y) (p : Mor X Z) (hi : i.Monic) (hp : p.Epic) : Sq Y Z where
  rel := (bip.lift i p).range
  single := by
    rintro y z z' ⟨x, h⟩ ⟨x', h'⟩
    simp only [bip.lift_apply] at h h'
    have : x = x' := hi (by
      rw [← bip.fst_pair (i x) (p x), h, ← bip.fst_pair (i x') (p x'), h']
      simp)
    subst x'
    rw [← bip.snd_pair y z, ← bip.snd_pair y z', ← h, ← h']
  onto := by
    intro z
    obtain ⟨x, rfl⟩ := hp z
    exact ⟨i x, x, by simp⟩

theorem span_has {i : Mor X Y} {p : Mor X Z} {hi hp} {y z} :
    (span i p hi hp).has y z ↔ ∃ x, i x = y ∧ p x = z := by
  change (∃ x, bip.lift i p x = _) ↔ _
  constructor
  · rintro ⟨x, h⟩
    refine ⟨x, ?_, ?_⟩
    · simpa using congrArg (bip.fst.act ·) h
    · simpa using congrArg (bip.snd.act ·) h
  · rintro ⟨x, rfl, rfl⟩; exact ⟨x, by simp⟩

/-- Epic yields subquotient. -/
def epi (f : Mor X Y) (h : f.Epic) : Sq X Y where
  rel := f.graph
  single := by simp +contextual
  onto := by simpa using (show ∀ y, ∃ x, f x = y from h)

@[simp] theorem epi_has {f : Mor X Y} {h} {x y} : (epi f h).has x y ↔ f x = y := by
  simp [epi, has]

/-- Reflexive subquotient relation. -/
def refl (X : C) : Sq X X := epi (aid X) fun x => ⟨x, by simp⟩

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem refl_has {x y} : (refl X).has x y ↔ x = y := by simp [refl]

/-- Product of subquotient relations. -/
def prod (r : Sq Z W) : Sq (bip X Z) (bip Y W) where
  rel :=
    (bip.lift (bip.fst.seq bip.fst) (bip.snd.seq bip.fst)).pull q.rel ⊓
    (bip.lift (bip.fst.seq bip.snd) (bip.snd.seq bip.snd)).pull r.rel
  single := by
    intro x y y'
    simp only [Sb.mem_inf, Mor.mem_pull, mem_rel, bip.lift_apply, Mor.seq_apply,
      bip.fst_pair, bip.snd_pair]
    intro h h'
    rw [← bip.pair_eta y, q.uniq h.1 h'.1, r.uniq h.2 h'.2, bip.pair_eta]
  onto := by
    intro y
    obtain ⟨x, hx⟩ := q.exists_has (bip.fst.act y)
    obtain ⟨z, hz⟩ := r.exists_has (bip.snd.act y)
    exact ⟨bip.pair x z, by simp [hx, hz]⟩

@[simp] theorem prod_has (r : Sq Z W) {x y} :
    (q.prod r).has x y ↔ q.has (bip.fst.act x) (bip.fst.act y) ∧
      r.has (bip.snd.act x) (bip.snd.act y) := by
  rw [has]; simp [prod]

theorem mem_seq (r : Sq Y Z) {x z} :
    bip.pair x z ∈ (q.prod (refl Z)).pull r.rel ↔ ∃ y, q.has x y ∧ r.has y z := by
  rw [mem_pull]
  simp only [mem_rel, prod_has, refl_has, bip.fst_pair, bip.snd_pair]
  constructor
  · rintro ⟨p, hr, hq, rfl⟩; exact ⟨_, hq, hr⟩
  · rintro ⟨y, hq, hr⟩; exact ⟨bip.pair y z, by simp [hq, hr]⟩

/-- Composite subquotient relation. -/
def seq (r : Sq Y Z) : Sq X Z where
  rel := (q.prod (refl Z)).pull r.rel
  single := by
    intro x z z'
    rw [mem_seq, mem_seq]
    rintro ⟨y, hq, hr⟩ ⟨y', hq', hr'⟩
    cases q.uniq hq hq'
    exact r.uniq hr hr'
  onto := fun z =>
    let ⟨y, hy⟩ := r.exists_has z
    let ⟨x, hx⟩ := q.exists_has y
    ⟨x, (q.mem_seq r).mpr ⟨y, hx, hy⟩⟩

theorem seq_has (r : Sq Y Z) {x z} :
    (q.seq r).has x z ↔ ∃ y, q.has x y ∧ r.has y z := mem_seq ..

end Sq
end OAI.NumberTheory.Langlands
