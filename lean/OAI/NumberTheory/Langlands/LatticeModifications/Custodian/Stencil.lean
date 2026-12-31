module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Square
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Clauses

/-!
# Stencil fees

A stencil element is a pair of unary fees and an offset.

A read criterion will require that a charge is accounted for by stencil
fees: arbitrarily well covered in cost by a finite maximum.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Epic Crate Register Filter
open scoped Topology

variable {X : Type*} {Y : Type*} {Z : Type*}

/-- A nonnegative bounded fee. -/
structure SmallFee (a : X → ℝ) : Prop where
  nonneg : 0 ≤ a
  bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, a x ≤ c

/-- A stencil element. Good behavior is separate. -/
structure Stencil (X : Type*) (Y : Type*) where
  west : X → ℝ
  east : Y → ℝ
  off : ℝ

namespace Stencil
variable (s : Stencil X Y)

/-- Test requirement, as a joint fee. -/
def req (l : Z → X) (r : Z → Y) : Z → ℝ :=
  eraseFee (combined l r s.west s.east) s.off

structure Good : Prop where
  west : SmallFee s.west
  east : SmallFee s.east
  off : 0 ≤ s.off

def swap : Stencil Y X := ⟨s.east, s.west, s.off⟩

def shift (d : X → ℝ) : Stencil X Y := ⟨s.west + d, s.east, s.off⟩

@[simp] theorem req_swap (l : Z → X) (r : Z → Y) : s.swap.req r l = s.req l r := by
  funext z; exact congrArg (fun t => max 0 (t - s.off)) (add_comm ..)

end Stencil

variable {a b : X → ℝ}

theorem SmallFee.const {c : ℝ} (hc : 0 ≤ c) : SmallFee (fun _ : X => c) :=
  ⟨fun _ => hc,c,hc,fun _ => le_rfl⟩

theorem SmallFee.zero : SmallFee (0 : X → ℝ) :=
  .const le_rfl

theorem SmallFee.add (ha : SmallFee a) (hb : SmallFee b) :
    SmallFee (a+b) := by
  obtain ⟨u,hu,f⟩ := ha.bound
  obtain ⟨v,hv,g⟩ := hb.bound
  exact ⟨fun _ => add_nonneg (ha.nonneg _) (hb.nonneg _),u+v,add_nonneg hu hv,
    fun _ => add_le_add (f _) (g _)⟩

theorem SmallFee.sup (ha : SmallFee a) (hb : SmallFee b) :
    SmallFee (a ⊔ b) := by
  obtain ⟨u,hu,f⟩ := ha.bound
  obtain ⟨v,hv,g⟩ := hb.bound
  exact ⟨ha.nonneg.trans le_sup_left, u ⊔ v, hu.trans le_sup_left,
    fun _ => sup_le_sup (f _) (g _)⟩

theorem SmallFee.erase (ha : SmallFee a) {t : ℝ} (ht : 0 ≤ t) :
    SmallFee (eraseFee a t) := by
  obtain ⟨u,hu,f⟩ := ha.bound
  exact ⟨eraseFee_nn _ _,u,hu,fun _ => max_le hu ((sub_le_self _ ht).trans (f _))⟩

theorem SmallFee.comp (ha : SmallFee a) (l : Y → X) : SmallFee (a ∘ l) := by
  obtain ⟨u,hu,f⟩ := ha.bound
  exact ⟨fun _ => ha.nonneg _,u,hu,fun _ => f _⟩

theorem SmallFee.combined (ha : SmallFee a) {b : Y → ℝ} (hb : SmallFee b)
    (l : Z → X) (r : Z → Y) : SmallFee (Register.combined l r a b) :=
  (ha.comp l).add (hb.comp r)

theorem SmallFee.maxFee {J : Type*} (s : Finset J) (f : J → X → ℝ)
    (h : ∀ j ∈ s, SmallFee (f j)) : SmallFee (Crate.maxFee s f) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [maxFee_empty]; exact .zero
  | @insert _ _ hj ih =>
    rw [maxFee_insert hj]
    rw [Finset.forall_mem_insert] at h
    exact h.1.sup (ih h.2)

variable {s : Stencil X Y}

theorem Stencil.Good.req (h : s.Good) (l : Z → X) (r : Z → Y) :
    SmallFee (s.req l r) :=
  (h.west.combined h.east l r).erase h.off

theorem Stencil.Good.swap (h : s.Good) : s.swap.Good := ⟨h.east,h.west,h.off⟩

theorem Stencil.Good.shift (h : s.Good) (ha : SmallFee a) : (s.shift a).Good :=
  ⟨h.west.add ha,h.east,h.off⟩

instance : Zero (Stencil X Y) := ⟨⟨0,0,0⟩⟩

theorem Stencil.Good.zero : (0 : Stencil X Y).Good := ⟨.zero,.zero,le_rfl⟩

@[simp] theorem Stencil.req_zero (l : Z → X) (r : Z → Y) :
    (0 : Stencil X Y).req l r = 0 := by
  funext z
  change max 0 ((0:ℝ)+0-0) = 0
  simp

theorem Stencil.req_zero_shift (ha : 0 ≤ a) (l : Z → X) (r : Z → Y) :
    ((0 : Stencil X Y).shift a).req l r = a ∘ l := by
  funext z
  change max 0 (0+a (l z)+0-0) = _
  rw [zero_add,add_zero,sub_zero]
  exact max_eq_right (ha (l z))

/-! Reading by fee tests. -/

variable {J I : Type*}

/-- Family of fees covers a charge, eventually up to any precision:
one finite subfamily suffices at each precision. Cost formulation. -/
def SamplesFee (U : UFrame I) (v : (Z → ℝ) → I → ℝ)
    (f : J → Z → ℝ) (a : Z → ℝ) : Prop :=
  ∀ ε > 0, ∃ s : Finset J, ∀ᶠ i in U.f, v (maxFee s f ⊔ a) i - v (maxFee s f) i ≤ ε

/-- Charge entails all test fees (the reverse inequality). -/
def EntailsFee (U : UFrame I) (v : (Z → ℝ) → I → ℝ)
    (a : Z → ℝ) (f : J → Z → ℝ) : Prop :=
  ∀ j, Tendsto (fun i => v (a ⊔ f j) i - v a i) U.f (𝓝 0)

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
