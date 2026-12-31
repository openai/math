module

public import OAI.NumberTheory.Langlands.KernelScalar
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Coefficients
public import OAI.NumberTheory.Langlands.HilbRepDual
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Permission.Basic

/-!
# Field-curve actions on powers and coefficient systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open FundamentalCurve.Context _root_.CategoryTheory ContinuousLinearMap

variable {K : Type} [Group K] [TopologicalSpace K]
  (B : OpenSubgroup K) {n m : ℕ}

/-- Unary motion as substitution. -/
def shift {Z : Type} [Monoid Z] (z : Z) : free Z 1 ⟶ free Z 1 :=
  Label.toOne ⟨0,z⟩

/-- Pack an element of the compact factor into a motion. -/
abbrev atZero {T : Type} (r : T) : TimeGroup T := (1,r)

/-- Leg-wise compact action upstairs. -/
def roll (r : Fin n → B) : free (TimeGroup K) n ⟶ free (TimeGroup K) n :=
  toFree (fun i => ⟨i,TimeGroup.incl B (atZero (r i))⟩)

lemma roll_unary (r : Fin 1 → B) :
    roll B r = shift (TimeGroup.incl B (atZero (r 0))) := by
  apply hom_ext
  intro i
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl

lemma roll_one : roll B (1 : Fin n → B) = 𝟙 _ := by
  ext <;> simp [roll, atZero]

lemma roll_mul (r s : Fin n → B) :
    roll B (r*s) = roll B s ≫ roll B r := by
  ext <;> simp [roll, atZero]

def relegs (f : Fin n → Fin m) : (Fin m → B) →* (Fin n → B) where
  toFun r := fun i => r (f i)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma roll_relabel (f : Fin n → Fin m) (r : Fin m → B) :
    roll B r ≫ relabel f = relabel f ≫ roll B (relegs B f r) := by
  ext <;> simp [roll, relabel, relegs]

/-- Actions restrict to actual permissions whenever these are stable;
covers the empty, full and nonzero-time permissions. -/
lemma roll_respects (P : Permission (TimeGroup K))
    (hp : ∀ p, ∀ r s : B, ∀ z ∈ P.perm p,
        (TimeGroup.incl B (atZero r))⁻¹ * z * TimeGroup.incl B (atZero s) ∈ P.perm p)
    (r : Fin P.n → B) : P.Respect P (roll B r) := by
  rw [Permission.respect_iff]
  intro p z hz
  rw [Permission.Allowed, dite_eq_left (by exact p.lt)]
  change (TimeGroup.incl B _)⁻¹ * (z * TimeGroup.incl B _) ∈ P.perm p
  rw [← mul_assoc]
  exact hp _ _ _ _ hz

lemma empty_respects {Z : Type} [Group Z] [TopologicalSpace Z] (P Q : Permission Z)
    (h : ∀ p, Q.perm p = ∅) (s : P.ctx ⟶ Q.ctx) : P.Respect Q s := by
  simp [Permission.respect_iff, h]

variable {B} (E : HilbRep (TimeGroup B))

/-- Right action, coefficient on a leg. -/
def atLeg (i : Fin n) (r : Fin n → B) : E →L[ℂ] E :=
  E.ρ (atZero (r i))⁻¹

/-- Right action, dual on one leg and primal on another,
using the identification as endomorphisms. -/
def atEnds (i j : Fin n) (r : Fin n → B) : EndC E →L[ℂ] EndC E :=
  (compL ℂ _ _ _ (atLeg E j r)).comp ((compL ℂ _ _ _).flip (atLeg E i r⁻¹))

lemma atLeg_one (i : Fin n) : atLeg E i 1 = .id ℂ E := by
  change E.ρ (1 : TimeGroup B)⁻¹ = _
  rw [inv_one, map_one]; rfl

lemma atLeg_mul (i : Fin n) (r s : Fin n → B) :
    atLeg E i (r*s) = (atLeg E i s).comp (atLeg E i r) := by
  rw [atLeg, show atZero ((r*s) i) = atZero (r i) * atZero (s i) by
    simp [atZero], mul_inv_rev, map_mul]
  rfl

lemma atEnds_apply (i j : Fin n) (r A x) :
    atEnds E i j r A x = atLeg E j r (A (atLeg E i r⁻¹ x)) := rfl

lemma atEnds_one (i j : Fin n) : atEnds E i j 1 = .id ℂ _ := by
  ext; simp [atEnds_apply, atLeg_one]

lemma atEnds_mul (i j : Fin n) (r s : Fin n → B) :
    atEnds E i j (r*s) = (atEnds E i j s).comp (atEnds E i j r) := by
  ext; simp [atEnds_apply, atLeg_mul]

lemma atLeg_relegs (f : Fin n → Fin m) (i) (r : Fin m → B) :
    atLeg E i (relegs B f r) = atLeg E (f i) r := rfl

lemma atEnds_relegs (f : Fin n → Fin m) (i j) (r : Fin m → B) :
    atEnds E i j (relegs B f r) = atEnds E (f i) (f j) r := rfl

lemma atLeg_inv_apply (i : Fin n) (r : Fin n → B) (x) :
    atLeg E i r⁻¹ (atLeg E i r x) = x := by
  rw [← comp_apply, ← atLeg_mul, mul_inv_cancel, atLeg_one, id_apply]

lemma feed_natural (i j : Fin n) (r : Fin n → B) (x A) :
    atLeg E j r (feed E x A) = feed E (atLeg E i r x) (atEnds E i j r A) := by
  simp [feed, atEnds_apply, atLeg_inv_apply]

lemma thenDo_natural (i j k : Fin n) (r : Fin n → B) (A C) :
    atEnds E i k r (thenDo E A C) =
      thenDo E (atEnds E i j r A) (atEnds E j k r C) := by
  ext
  simp [thenDo, atEnds_apply, atLeg_inv_apply]

lemma tr_natural [FiniteDimensional ℂ E] (i : Fin n) (r : Fin n → B) (A) :
    tr E (atEnds E i i r A) = tr E A := by
  let X := atLeg E i r
  let Y := atLeg E i r⁻¹
  change LinearMap.trace ℂ E (X.toLinearMap ∘ₗ A.toLinearMap ∘ₗ Y.toLinearMap) =
    LinearMap.trace ℂ E A.toLinearMap
  have h : Y.toLinearMap ∘ₗ X.toLinearMap = LinearMap.id := by
    ext; exact atLeg_inv_apply _ _ _ _
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, h, LinearMap.comp_id]

section

variable [IsTopologicalGroup K] [BaireSpace (TimeGroup B)]

lemma dual_atLeg (i : Fin n) (r : Fin n → B) (l x) :
    atLeg E.dual i r l x = l (atLeg E i r⁻¹ x) := by
  change l (E.ρ ((atZero (r i))⁻¹)⁻¹ x) = _
  simp [atLeg, atZero]

lemma evaluate_natural (i : Fin n) (r : Fin n → B) (x l) :
    evaluate E (atLeg E i r x) (atLeg E.dual i r l) = evaluate E x l := by
  exact (dual_atLeg E i r l _).trans (congrArg l (atLeg_inv_apply ..))

lemma outer_natural (i j : Fin n) (r : Fin n → B) (l x) :
    atEnds E i j r (outer E l x) =
      outer E (atLeg E.dual i r l) (atLeg E j r x) := by
  ext y
  simp [outer, atEnds_apply]
  exact congrArg (· • atLeg E j r x) (dual_atLeg E i r l y).symm

end

def conjug (z : TimeGroup B) : (Fin 1 → B) →* (Fin 1 → B) where
  toFun r := fun i => z.2 * r i * z.2⁻¹
  map_one' := by ext i; simp
  map_mul' r s := by ext i; simp [mul_assoc]

private lemma conjug_mul (z : TimeGroup B) (r : Fin 1 → B) :
    z * atZero (r 0) = atZero (conjug z r 0) * z := by
  apply Prod.ext <;> simp [conjug, atZero]

lemma roll_shift (z : TimeGroup B) (r : Fin 1 → B) :
    roll B r ≫ shift (TimeGroup.incl B z) =
      shift (TimeGroup.incl B z) ≫ roll B (conjug z r) := by
  rw [roll_unary, roll_unary]
  apply hom_ext
  intro i
  refine Label.ext rfl ?_
  change TimeGroup.incl B z * TimeGroup.incl B (atZero (r 0)) =
    TimeGroup.incl B (atZero (conjug z r 0)) * TimeGroup.incl B z
  rw [← map_mul, ← map_mul, conjug_mul]

lemma atLeg_shift (z : TimeGroup B) (r : Fin 1 → B) :
    (atLeg E 0 r).comp (E.ρ z⁻¹) =
      (E.ρ z⁻¹).comp (atLeg E 0 (conjug z r)) := by
  change E.ρ (atZero (r 0))⁻¹ * E.ρ z⁻¹ = E.ρ z⁻¹ * E.ρ (atZero (conjug z r 0))⁻¹
  rw [← map_mul, ← map_mul, ← mul_inv_rev, ← mul_inv_rev, conjug_mul]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
