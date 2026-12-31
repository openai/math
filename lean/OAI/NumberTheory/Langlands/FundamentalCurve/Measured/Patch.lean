module

public import Mathlib.Topology.Sets.Closeds
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.Basic.Real.Basic

/-!
# A Stone patch of primes

Compact parameter space for primes, equipped with a full-support probability
on its clopens. For each element the nonvanishing locus is clopen. We'll use
locally-rational functions interpreted at these primes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

open TopologicalSpace

/-- Measured patch of primes. -/
structure Patch (R : Type) [CommRing R] where
  X : Type
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  ideal : X → Ideal R
  [prime : ∀ x, (ideal x).IsPrime]
  clopen (a) : IsClopen {x | a ∉ ideal x}
  mass : Clopens X → ℝ
  mass_top : mass ⊤ = 1
  pos {s} : s ≠ ⊥ → 0 < mass s
  mass_sup {s t} : Disjoint s t → mass (s ⊔ t) = mass s + mass t

attribute [instance] Patch.top Patch.compact Patch.prime

namespace Patch

variable {R : Type} [CommRing R] (P : Patch R)

/-- Tiles in the patch. -/
abbrev Tile := Clopens P.X

/-- Nonvanishing tile. -/
def D (a : R) : P.Tile := ⟨_, P.clopen a⟩

lemma mem_D {x : P.X} {a} : x ∈ P.D a ↔ a ∉ P.ideal x := .rfl

lemma mem_D_compl {x : P.X} {a} : x ∈ (P.D a)ᶜ ↔ a ∈ P.ideal x := not_not

@[simp] lemma mass_bot : P.mass ⊥ = 0 := by
  simpa using P.mass_sup (s := ⊥) disjoint_bot_right

lemma nonneg (s) : 0 ≤ P.mass s := by
  by_cases h : s = ⊥
  · simp [h]
  · exact (P.pos h).le

lemma mono {s t} (h : s ≤ t) : P.mass s ≤ P.mass t := by
  rw [← sdiff_sup_cancel h, P.mass_sup disjoint_sdiff_self_left]
  exact le_add_of_nonneg_left (P.nonneg _)

lemma mass_le_one (s) : P.mass s ≤ 1 := (P.mono le_top).trans P.mass_top.le

@[simp] lemma D_zero : P.D 0 = ⊥ := SetLike.ext fun _ => by
  change 0 ∉ _ ↔ False
  simp

@[simp] lemma D_one : P.D 1 = ⊤ := SetLike.ext fun _ => by
  change 1 ∉ _ ↔ True
  exact iff_true_intro (Ideal.IsPrime.one_notMem inferInstance)

lemma D_mul (a b) : P.D (a * b) = P.D a ⊓ P.D b := SetLike.ext fun x =>
  (not_congr (P.prime x).mul_mem_iff_mem_or_mem).trans not_or

end Patch

/-- A binary partition in a Boolean algebra. -/
structure Split {C : Type*} [BooleanAlgebra C] (s l r : C) : Prop where
  disjoint : Disjoint l r
  sup : l ⊔ r = s

lemma Split.left {C : Type*} [BooleanAlgebra C] {s l r : C} (d : Split s l r) : l ≤ s := by
  rw [← d.sup]; exact le_sup_left

lemma Split.right {C : Type*} [BooleanAlgebra C] {s l r : C} (d : Split s l r) : r ≤ s := by
  rw [← d.sup]; exact le_sup_right

lemma split_cut {C : Type*} [BooleanAlgebra C] {s t : C} (h : t ≤ s) :
    Split s t (s \ t) := ⟨disjoint_sdiff_self_right, sup_sdiff_cancel_right h⟩

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {s : Clopens X}

/-- Induction on a clopen by binary splits. -/
lemma tile_induction (Q : ∀ t : Clopens X, t ≤ s → Prop)
    (bot : Q ⊥ bot_le)
    (glue : ∀ t l r (h : t ≤ s) (d : Split t l r),
      Q l (d.left.trans h) → Q r (d.right.trans h) → Q t h)
    (loc : ∀ x ∈ s, ∃ u : Clopens X, x ∈ u ∧ ∀ t (h : t ≤ s), t ≤ u → Q t h) :
    Q s le_rfl := by
  have hs : IsCompact (s : Set X) := s.isClosed.isCompact
  let p (a : Set X) := ∃ u : Clopens X, a ⊆ u ∧ ∀ t (h : t ≤ s), t ≤ u → Q t h
  suffices p s from this.elim (fun _ h => h.2 _ le_rfl h.1)
  apply hs.induction_on (p := p)
  · refine ⟨⊥,Set.empty_subset _, fun t h ht => ?_⟩
    obtain rfl := le_bot_iff.mp ht
    exact bot
  · rintro a b h ⟨u,hu,pu⟩
    exact ⟨u,h.trans hu,pu⟩
  · rintro a b ⟨u,hu,pu⟩ ⟨v,hv,pv⟩
    refine ⟨u ⊔ v, Set.union_subset_union hu hv, fun t h ht => ?_⟩
    have d : Split t (t ⊓ u) (t \ (t ⊓ u)) := split_cut inf_le_left
    refine glue _ _ _ h d (pu _ _ inf_le_right) (pv _ _ ?_)
    intro x hx
    exact (show x ∈ u ∨ x ∈ v from ht hx.1).resolve_left (fun m => hx.2 ⟨hx.1, m⟩)
  · intro x hx
    obtain ⟨u,hx,pu⟩ := loc x hx
    exact ⟨u, mem_nhdsWithin_of_mem_nhds (u.isOpen.mem_nhds hx), u, le_rfl, pu⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
