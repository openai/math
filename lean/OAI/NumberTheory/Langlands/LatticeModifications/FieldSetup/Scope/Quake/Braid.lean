module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ActualAPI

/-!
# Paths of bounded length and separation loss through changes of order
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

/-- Bounded-cost crossing, actual exchange case. -/
def Cross (q : l.Quake) (c : ℝ) : Prop :=
  ∃ i j, q.shape.Adjacent i j ∧ ∃ t,
    Exchange.Separates (q.tag (.inl i)) (q.tag (.inl j)) t ∧ -Real.log ‖t‖ ≤ c

section
variable {q r a : l.Quake} {s t u : Bool}

namespace Complete

def unify (h : q.Complete) (s) (x : q.String s) : q.Pair :=
  (h.proj s).symm ⟨x,MGL.toAuto 1⟩

lemma unify_string (h : q.Complete) (s) (x : q.String s) :
    (h.unify s x).string s = x :=
  congrArg Site.string ((h.proj s).apply_symm_apply ⟨_,_⟩)

lemma agree (h : q.Complete) {x y : q.Pair} (e : x.string s = y.string s) :
    x.string = y.string := by
  have : x = {y with label := x.label} :=
    (h s).1 (Site.ext e rfl)
  have hh := congrArg Pair.string this
  exact hh

lemma unify_pair (h : q.Complete) (s) (x : q.Pair) :
    (h.unify s (x.string s)).string = x.string :=
  h.agree (h.unify_string _ _)

def through (h : q.Complete) (s t) : q.String s ≃ q.String t where
  toFun x := (h.unify s x).string t
  invFun y := (h.unify t y).string s
  left_inv _ := by dsimp; rw [unify_pair,unify_string]
  right_inv _ := by dsimp; rw [unify_pair,unify_string]

@[simp] lemma through_symm (h : q.Complete) (s t) :
    (h.through s t).symm = h.through t s := rfl

lemma through_eq (h : q.Complete) (s t) (x : q.Pair) :
    h.through s t (x.string s) = x.string t :=
  congrFun (h.unify_pair s x) t

lemma pairing (h : q.Complete) (s t) (x : q.String s) :
    ∃ y : q.Pair, y.string s = x ∧ y.string t = h.through s t x :=
  ⟨_,h.unify_string s x,rfl⟩

end Complete

end

/-- One move, with its string transport both ways. -/
inductive Strand (c : ℝ) : ∀ {q r : l.Quake} {s t}, (q.String s ≃ r.String t) → Prop where
  | same {q s r t} (h : Same q s r t) : Strand c h.equiv
  | forward {i q s r t} (h : Rotate i q s r t) : Strand c h.equiv
  | backward {i q s r t} (h : Rotate i q s r t) : Strand c h.equiv.symm
  | cross {q : l.Quake} (h : Cross q c) (hc : Complete q) (s t) : Strand c (hc.through s t)

/-- A chain of such moves. -/
inductive Braid (c : ℝ) : ∀ (_ : ℕ) {q r : l.Quake} {s t}, (q.String s ≃ r.String t) → Prop where
  | nil (q : l.Quake) (s) : Braid c 0 (Equiv.refl (q.String s))
  | cons {n : ℕ} {q r a : l.Quake} {s t u} {f : q.String s ≃ r.String t}
      {g : r.String t ≃ a.String u} (h : Strand c f) (more : Braid c n g) :
      Braid c (n+1) (f.trans g)

variable {q r a : l.Quake} {s t u : Bool} {f : q.String s ≃ r.String t}
  {g : r.String t ≃ a.String u} {c d : ℝ} {n m : ℕ}

lemma Cross.mono (h : q.Cross c) (le : c ≤ d) : q.Cross d := by
  obtain ⟨i,j,h,t,k,g⟩ := h
  exact ⟨i,j,h,t,k,g.trans le⟩

lemma Same.equiv_symm (h : Same q s r t) : h.equiv.symm = h.symm.equiv := rfl

lemma Strand.symm (h : Strand c f) : Strand c f.symm := by
  cases h with
  | same h => exact .same h.symm
  | forward h => exact .backward h
  | backward h => exact .forward h
  | cross h hc => exact .cross h hc ..

lemma Strand.mono (h : Strand c f) (le : c ≤ d) : Strand d f := by
  cases h with
  | same h => exact .same h
  | forward h => exact .forward h
  | backward h => exact .backward h
  | cross h hc => exact .cross (h.mono le) hc ..

lemma Strand.braid (h : Strand c f) : Braid c 1 f := .cons h (.nil ..)

lemma Braid.trans (h : Braid c n f) (k : Braid c m g) : Braid c (n+m) (f.trans g) := by
  induction h with
  | nil => rwa [Nat.zero_add]
  | cons h _ ih =>
      rw [Nat.succ_add]
      have hh := Braid.cons h (ih k)
      exact hh

lemma Braid.symm (h : Braid c n f) : Braid c n f.symm := by
  induction h with
  | nil => exact .nil ..
  | cons h _ ih =>
      have hh := ih.trans h.symm.braid
      exact hh

lemma Braid.mono (h : Braid c n f) (le : c ≤ d) : Braid d n f := by
  induction h with
  | nil => exact .nil ..
  | cons h _ ih => exact .cons (h.mono le) ih
