module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier

/-!
# Remarking pairs and poses

Left action, so labels are acted on (from the right) by the inverse.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace FieldSetup.Scope.Quake.Pair

variable {q : l.Quake}

def remark (x : q.Pair) (j : l.J) : q.Pair where
  string s := q.shift j (x.string s)
  label := letI := l.action; MulOpposite.op j⁻¹ • x.label
  compat := x.compat.shift j

@[simp] lemma remark_string (x : q.Pair) (j : l.J) (s) :
    (x.remark j).string s = q.shift j (x.string s) := rfl

lemma remark_label (x : q.Pair) (j : l.J) : letI := l.action
    (x.remark j).label = MulOpposite.op j⁻¹ • x.label := rfl

@[simp] lemma remark_one (x : q.Pair) : x.remark 1 = x := by
  let := l.action
  exact Pair.ext (by funext; simp) (by simp [remark_label])

lemma remark_mul (x : q.Pair) (j k : l.J) :
    x.remark (j*k) = (x.remark k).remark j := by
  let := l.action
  exact Pair.ext (by funext; simp [shift_mul]) (by simp [remark_label, mul_smul])

end FieldSetup.Scope.Quake.Pair

namespace Venue.Pose
variable {v : Venue l y} {Z : Finset ℕ}

def remark (P : v.Pose Z) (j : Z → l.J) : v.Pose Z :=
  ⟨fun k => (P.pair k).remark (j k), P.offset⟩

@[simp] lemma pair_remark (P : v.Pose Z) (j : Z → l.J) (k : Z) :
    (P.remark j).pair k = (P.pair k).remark (j k) := rfl

@[simp] lemma offset_remark (P : v.Pose Z) (j : Z → l.J) :
    (P.remark j).offset = P.offset := rfl

@[simp] lemma remark_one (P : v.Pose Z) : P.remark 1 = P :=
  Pose.ext (by funext; simp) rfl

lemma remark_mul (P : v.Pose Z) (j k : Z → l.J) :
    P.remark (j*k) = (P.remark k).remark j :=
  Pose.ext (funext fun _ => FieldSetup.Scope.Quake.Pair.remark_mul ..) rfl

end Venue.Pose

namespace Station
variable {I : Type*} (r : Station I l y)

def AllowsMark (A : Badges) (n : ℕ) (i : I) (P : r.poses A i) : Prop :=
  ∃ j, r.Allows A n i (P.remark j)

variable {r} {A : Badges} {n m : ℕ} {i : I} {P : r.poses A i}

lemma Allows.mark (h : r.Allows A n i P) : r.AllowsMark A n i P :=
  ⟨1, by simpa⟩

lemma AllowsMark.mono (h : r.AllowsMark A n i P) (hn : n ≤ m) : r.AllowsMark A m i P :=
  h.imp fun _ hj => hj.mono hn

lemma AllowsMark.remark (h : r.AllowsMark A n i P) (k : A.slots → l.J) :
    r.AllowsMark A n i (P.remark k) := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j * k⁻¹, by rwa [← Venue.Pose.remark_mul, inv_mul_cancel_right]⟩

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
