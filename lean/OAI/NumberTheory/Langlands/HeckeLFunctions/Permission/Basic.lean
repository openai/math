module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Pair
public import OAI.NumberTheory.Langlands.FundamentalCurve.Context
public import Mathlib.Topology.Basic

/-!
# Category of permissions

Paper 3, `def:markers`. A nonempty tuple of legs with open graph permissions.
We encode the arrow condition by saying *every allowed graph pulls back to an
allowed graph*. On a repeated leg "allowed" means "not the identity".
The lemma `respect_iff` gives precisely the three-case arrow condition of the paper.

`P.ctx` is the free context; `f.sub` is the underlying substitution.
-/

@[expose] public section

open CategoryTheory
open OAI.NumberTheory.Langlands.FundamentalCurve Context

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

/-- A power (number of legs), together with open permissions on pairs. -/
structure Permission (Z : Type) [TopologicalSpace Z] where
  n : ℕ
  pos : 0 < n
  perm : PairIdx n → Set Z
  isOpen : ∀ p, IsOpen (perm p)

namespace Permission

variable {Z : Type} [TopologicalSpace Z]

/-- Underlying free context. -/
abbrev ctx (P : Permission Z) := Context.free Z P.n

/-- A single leg. -/
abbrev single (Z : Type) [TopologicalSpace Z] : Permission Z :=
  ⟨1, Nat.zero_lt_succ _, fun _ => Set.univ, fun _ => isOpen_univ⟩

/-- Two legs. -/
abbrev pair (U : Set Z) (h : IsOpen U) : Permission Z :=
  ⟨2, Nat.zero_lt_succ _, fun _ => U, fun _ => h⟩

variable [Group Z]

/-- Whether the graph with equation `x = y` between the two labels
(including their translations) is allowed. -/
def Allowed (P : Permission Z) (x y : Label P.ctx) : Prop :=
  if h : x.leg < y.leg then x.z⁻¹ * y.z ∈ P.perm ⟨_, _, h⟩
  else if h : y.leg < x.leg then y.z⁻¹ * x.z ∈ P.perm ⟨_, _, h⟩
  else x.z ≠ y.z

/-- Whether a substitution respects permissions. -/
def Respect (P Q : Permission Z) (s : P.ctx ⟶ Q.ctx) : Prop :=
  ∀ ⦃x y⦄, Q.Allowed x y → P.Allowed (s.pull x) (s.pull y)

/-- Arrow: substitution respecting permissions. -/
@[ext]
structure Hom (P Q : Permission Z) where
  sub : P.ctx ⟶ Q.ctx
  respect : P.Respect Q sub

instance : SmallCategory (Permission Z) where
  Hom := Hom
  id P := ⟨𝟙 _, fun _ _ h => by simpa only [id_pull]⟩
  comp f g := ⟨f.sub ≫ g.sub, fun _ _ h => by
    simp only [comp_pull]
    exact f.respect (g.respect h)⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

variable {P Q R : Permission Z}

@[ext]
lemma hom_ext {f g : P ⟶ Q} (h : f.sub = g.sub) : f = g := Hom.ext h

@[simp]
lemma id_sub : (𝟙 P : P ⟶ P).sub = 𝟙 _ := rfl

@[simp]
lemma comp_sub (f : P ⟶ Q) (g : Q ⟶ R) : (f ≫ g).sub = f.sub ≫ g.sub := rfl

variable {x y : Label P.ctx}

lemma allowed_lt (h : x.leg < y.leg) :
    P.Allowed x y ↔ x.z⁻¹ * y.z ∈ P.perm ⟨_, _, h⟩ := by
  simp [Allowed, h]

lemma allowed_gt (h : y.leg < x.leg) :
    P.Allowed x y ↔ y.z⁻¹ * x.z ∈ P.perm ⟨_, _, h⟩ := by
  simp [Allowed, h, not_lt_of_ge h.le]

lemma allowed_eq (h : x.leg = y.leg) : P.Allowed x y ↔ x.z ≠ y.z := by
  simp [Allowed, h]

lemma allowed_comm : P.Allowed x y ↔ P.Allowed y x := by
  rcases lt_trichotomy x.leg y.leg with h | h | h
  · rw [allowed_lt h, allowed_gt h]
  · rw [allowed_eq h, allowed_eq h.symm, ne_comm]
  · rw [allowed_gt h, allowed_lt h]

lemma allowed_mul (z : Z) : P.Allowed (z • x) (z • y) ↔ P.Allowed x y := by
  simp [Allowed, mul_assoc]

/-- Condition of `def:markers`, testing each pair separately; use
`allowed_lt`, `allowed_gt` or `allowed_eq` according to the legs of the labels.
On equal legs, `x ≠ z y` is the requirement that `xy⁻¹` not lie in
the permission. -/
lemma respect_iff (s : P.ctx ⟶ Q.ctx) :
    P.Respect Q s ↔
      ∀ p, ∀ z ∈ Q.perm p, P.Allowed (s.label p.i) (z • s.label p.j) := by
  constructor
  · intro h p z hz
    have := h (x := coord _ p.i) (y := z • coord _ p.j) (by
      rw [allowed_lt p.lt]
      simpa)
    rw [pull_smul, Subst.pull_coord, Subst.pull_coord] at this
    exact this
  · intro h
    have step (x y : Label Q.ctx) (hxy : x.leg < y.leg) (ha : Q.Allowed x y) :
        P.Allowed (s.pull x) (s.pull y) := by
      rw [allowed_lt hxy] at ha
      have hb : P.Allowed (s.label x.leg) ((x.z⁻¹ * y.z) • s.label y.leg) := h _ _ ha
      rw [← allowed_mul x.z, ← mul_smul, mul_inv_cancel_left] at hb
      exact hb
    intro x y ha
    rcases lt_trichotomy x.leg y.leg with hxy | hxy | hxy
    · exact step x y hxy ha
    · rw [allowed_eq hxy] at ha
      rw [allowed_eq (by simp [hxy])]
      simpa [hxy]
    · rw [allowed_comm]
      exact step y x hxy (allowed_comm.mp ha)

/-- Substitution from a single label. -/
def ofLabel (x : Label P.ctx) : P ⟶ single Z :=
  ⟨x.toOne, (respect_iff _).mpr (fun p => isEmptyElim (α := PairIdx 1) p)⟩

@[simp]
lemma ofLabel_sub (x : Label P.ctx) : (ofLabel x).sub = x.toOne := rfl

end Permission

end OAI.NumberTheory.Langlands.HeckeLFunctions
