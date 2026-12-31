module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Nest
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Braid

/-!
# Rotation-only access to an alignment

Spinning preserves the same tag collection up to turning, and works for
all inputs (no closeness needed). This special kind of braid has
applications to positive-depth interpolation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

def turned (k : S.Leg → ℤ) (z : S.Timbre p) : S.Timbre p
  | .inl i => Tag.F (k i) (z (.inl i))
  | .inr j => z (.inr j)

namespace Scope
namespace Quake

set_option autoImplicit true in
set_option backward.isDefEq.respectTransparency.types false in
inductive Spin : ∀ (_ : ℕ) {q r : l.Quake} {s t}, (q.String s ≃ r.String t) → Prop where
  | nil (q : l.Quake) (s) : Spin 0 (Equiv.refl (q.String s))
  | same (h : Same q s r t) : Spin 1 h.equiv
  | forward (h : Rotate i q s r t) : Spin 1 h.equiv
  | backward (h : Rotate i q s r t) : Spin 1 h.equiv.symm
  | trans {m n : ℕ} {q r a : l.Quake} {s t u} {f : q.String s ≃ r.String t}
      {g : r.String t ≃ a.String u} (h : Spin m f) (more : Spin n g) :
      Spin (m+n) (f.trans g)

variable {q r : l.Quake} {s t : Bool} {f : q.String s ≃ r.String t} {n : ℕ}

lemma Spin.braid (h : Spin n f) (c : ℝ) : Braid c n f := by
  induction h with
  | nil => exact .nil ..
  | same h => exact Strand.braid (.same h)
  | forward h => exact Strand.braid (.forward h)
  | backward h => exact Strand.braid (.backward h)
  | trans _ _ i j => exact i.trans j

lemma Spin.symm (h : Spin n f) : Spin n f.symm := by
  induction h with
  | nil => exact .nil ..
  | same h => exact .same h.symm
  | forward h => exact .backward h
  | backward h => exact .forward h
  | trans _ _ i j => rw [add_comm]; exact j.trans i

end Quake
namespace Nest

variable (t : l.Nest)

structure Spinner where
  ready : t.Ready
  rig : l.Rig
  k : S.Leg → ℤ
  n : ℕ
  e (z : S.Timbre p) : (t.cue z).String false ≃ rig.String (turned k z)
  spin (z) : Quake.Spin n (e z)
  cm (z B d) : e z ((t.pose ready z B d).string false) =
    rig.cm B (turned k z)

def Spun := Nonempty t.Spinner

def Spinner.Lit {t : l.Nest} (a : t.Spinner) (z : S.Timbre p) :=
  ∃ β, (a.rig.cue (turned a.k z)).Lit a.rig.active β

def Shines (z : S.Timbre p) := ∃ a : t.Spinner, a.Lit z

variable {t}

lemma Spun.ready (h : t.Spun) : t.Ready := by
  obtain ⟨a⟩ := h
  exact a.ready

lemma Shines.spun {z} (h : t.Shines z) : t.Spun := by
  obtain ⟨a,_⟩ := h
  exact ⟨a⟩
