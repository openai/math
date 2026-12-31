module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core

/-!
# Zig-zag drift of a wire pair

Paths of isomorphisms of joint meal wires. Each edge changes X (resp. Y)
by a map at lamp years, with the isomorphism coming from compatible maps
along the joint wire. Needed to move a rectangle bound within one era.

No recipe/validity/grade assumptions on the paths themselves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Cuisine Filter
open scoped Ac

variable {I : Type} {M : Machine I} {U : UFrame I}
variable {p : Lamps M} [Serre.Available.{0}]

/-- A presentation of the joint wire as X ⊗ Y along years
(may be ill-behaved at bad years). -/
def Pattern (M : Machine I) (X Y Z : Batch M.N) : Type :=
  ∀ i, Mor (M.value X i ⊗ₒ M.value Y i) (M.value Z i)

variable {X Y Z : Batch M.N}

variable (U p)

def Pattern.hit (q : Pattern M X Y Z) (i : I) :
    Mor ((p i).eval (M.value X i ⊗ₒ M.value Y i)) (glow p Z i) :=
  (p i).eval.map (q i)

structure Lined (q : Pattern M X Y Z) : Prop where
  fit : (plank U p).ok (glow p X)
  fitY : (plank U p).ok (glow p Y)
  fitZ : (plank U p).ok (glow p Z)
  iso : ∀ᶠ i in U.f, (q.hit p i).IsIso

/-- Elementary change of X-wire for fixed Y. -/
def IsX {X' Z'} (q : Pattern M X Y Z) (q' : Pattern M X' Y Z')
    (β : Mor (meal U p Z) (meal U p Z')) : Prop :=
  ∃ (f : ∀ i, Mor (glow p X i) (glow p X' i))
    (g : ∀ i, Mor (glow p Z i) (glow p Z' i)),
    ((plank U p).totalMap _ _ f).IsIso ∧ (plank U p).totalMap _ _ g = β ∧
    ∀ᶠ i in U.f, q.hit p i ≫ₐ g i = (p i).eye.active.wr (f i) _ ≫ₐ q'.hit p i

/-- Change of X-wire along a zig-zag. -/
inductive ChangesX : {X Z X' Z' : Batch M.N} → Pattern M X Y Z → Pattern M X' Y Z' →
    IsoA (meal U p Z) (meal U p Z') → Prop where
  | edge {q q' b} : Lined U p q → Lined U p q' → IsX U p q q' b.hom → ChangesX q q' b
  | symm {q q' b} : ChangesX q q' b → ChangesX q' q b.symm
  | trans {q q' q'' b c} : ChangesX q q' b → ChangesX q' q'' c → ChangesX q q'' (b.trans c)

/-- Fresh elementary change of Y-wire. -/
def IsY {Y' Z'} (q : Pattern M X Y Z) (q' : Pattern M X Y' Z')
    (r : Region M) (β : Mor (meal U p Z) (meal U p Z')) : Prop :=
  ∃ (f : ∀ i, Mor (glow p Y i) (glow p Y' i))
    (g : ∀ i, Mor (glow p Z i) (glow p Z' i)),
    (plank U p).totalMap _ _ g = β ∧
    ∀ᶠ i in U.f, (p i).eye.store.Supports (r i) (f i) ∧
      q.hit p i ≫ₐ g i = (p i).eye.active.wl _ (f i) ≫ₐ q'.hit p i

/-- Change of Y-wire supported in r. -/
inductive ChangesY (r : Region M) : {Y Z Y' Z' : Batch M.N} →
    Pattern M X Y Z → Pattern M X Y' Z' → IsoA (meal U p Z) (meal U p Z') → Prop where
  | edge {q q' b} : Lined U p q → Lined U p q' → IsY U p q q' r b.hom → ChangesY r q q' b
  | symm {q q' b} : ChangesY r q q' b → ChangesY r q' q b.symm
  | trans {q q' q'' b c} : ChangesY r q q' b → ChangesY r q' q'' c → ChangesY r q q'' (b.trans c)

variable {U p} {X' Y' Z' : Batch M.N}

theorem ChangesX.ends {q : Pattern M X Y Z} {q' : Pattern M X' Y Z'} {b}
    (h : ChangesX U p q q' b) : Lined U p q ∧ Lined U p q' := by
  induction h with
  | edge h₁ h₂ _ => exact ⟨h₁, h₂⟩
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact ⟨i.1, j.2⟩

theorem ChangesY.ends {q : Pattern M X Y Z} {q' : Pattern M X Y' Z'} {b r}
    (h : ChangesY U p r q q' b) : Lined U p q ∧ Lined U p q' := by
  induction h with
  | edge h₁ h₂ _ => exact ⟨h₁, h₂⟩
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact ⟨i.1, j.2⟩

variable {α : Type*}

/-- Any statistic invariant along X-edges remains invariant along X-zig-zags. -/
theorem ChangesX.conserves
    (d : {X Z : Batch M.N} → Pattern M X Y Z → Sb (meal U p Z) → α)
    (hd : ∀ {X Z X' Z'} (q : Pattern M X Y Z) (q' : Pattern M X' Y Z')
      (b : IsoA (meal U p Z) (meal U p Z')),
      Lined U p q → Lined U p q' → IsX U p q q' b.hom →
      ∀ K, d q K = d q' (b.hom.push K))
    {q : Pattern M X Y Z} {q' : Pattern M X' Y Z'} {b}
    (h : ChangesX U p q q' b) : ∀ K, d q K = d q' (b.hom.push K) := by
  induction h with
  | edge h₁ h₂ h => exact hd _ _ _ h₁ h₂ h
  | symm _ ih =>
    intro K
    change d _ K = d _ ((IsoA.inv _).push K)
    rw [ih, ← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]
  | trans _ _ i j =>
    intro K
    rw [i, j, ← Mor.seq_push]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
