module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.Quake

/-!
# Marking windows in a quake

Change of marking and shift by the full label chart group.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)

abbrev Window := l.geometry.Frame

/-- View is a right action, so the string is to be changed
by left shift through the **inverse** of the marking element in w. -/
abbrev view : AutoSpace S.n F → l.Window → AutoSpace S.n F :=
  letI := l.action
  l.geometry.view

namespace Quake

variable {l} (q : l.Quake) {s : Bool}

def shift (j : l.J) (x : q.String s) : q.String s :=
  l.field.shift _ j x

@[simp] lemma shift_lat (j) (x : q.String s) (i) :
    (q.shift j x).lat i = l.field.gauge j • x.lat i := rfl
@[simp] lemma shift_aux (j) (x : q.String s) (i) :
    (q.shift j x).aux i = x.aux i := rfl
@[simp] lemma shift_one (x : q.String s) : q.shift 1 x = x :=
  l.field.shift_one _ _
lemma shift_mul (j j') (x : q.String s) : q.shift (j * j') x = q.shift j (q.shift j' x) :=
  l.field.shift_mul ..

variable {q}

lemma Compat.shift {x y} (h : q.Compat x y) (j) :
    q.Compat (q.shift j x) (q.shift j y) :=
  ⟨h.1, fun _ _ hp ↦ by rw [shift_lat, shift_lat, h.2 _ _ hp]⟩

def Site.window (x : q.Site s) (w : l.Window) : q.Site s :=
  ⟨q.shift w.2.1⁻¹ x.string, l.view x.label w⟩

def Pair.window (x : q.Pair) (w : l.Window) : q.Pair :=
  ⟨fun s ↦ q.shift w.2.1⁻¹ (x.string s), l.view x.label w, x.compat.shift _⟩

lemma Pair.site_window (x : q.Pair) (w : l.Window) (s) :
    (x.window w).site s = (x.site s).window w := rfl

end Quake
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
