module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Cleave
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Stall
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Projection

/-!
# Slot split
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

structure Yoke (X : Role U r) (Z : Finset ℕ) where
  c : Cleave X
  L : Finset ℕ
  R : Finset ℕ
  west : c.west.slots = L
  east : c.east.slots = R
  eq : L ∪ R = Z
  dis : Disjoint L R

namespace Yoke

variable {X : Role U r} (s : Yoke X Z)

include s in
lemma slots : X.A.slots = Z := by
  rw [← s.c.cat.cover_slots, s.west, s.east, s.eq]

lemma lmem : s.L ⊆ Z := Finset.Subset.trans Finset.subset_union_left s.eq.le
lemma rmem : s.R ⊆ Z := Finset.Subset.trans Finset.subset_union_right s.eq.le

lemma apart : Disjoint s.c.west.slots s.c.east.slots := by
  rw [s.west, s.east]
  exact s.dis

private lemma staff {A D : Badges} {N : Stand r.v Z} {L}
    (h : N.Staffed r D U) (l : L ⊆ Z) (e : A.slots = L)
    (a : ∀ k ∈ A.slots, D.atSlot k = A.atSlot k) :
    (N.restrict l).Staffed r A U := by
  refine ⟨e, fun k => ?_⟩
  obtain ⟨f, hf, hfx⟩ := h.2 ⟨k, l k.2⟩
  refine ⟨f, ?_, hfx⟩
  rw [Station.Fast, ← a k (e.ge k.2)]
  exact hf

lemma stall_left {N : Stand r.v Z} (h : X.Stall N) :
    s.c.left.Stall (N.restrict s.lmem) :=
  ⟨s.c.left_active_disjoint h.active s.apart,
    fun _ => h.good _, staff h.staff _ s.west (fun _ => s.c.cat.slotLeft s.apart)⟩

lemma stall_right {N : Stand r.v Z} (h : X.Stall N) :
    s.c.right.Stall (N.restrict s.rmem) :=
  ⟨s.c.right_active, fun _ => h.good _,
    staff h.staff _ s.east (fun _ => s.c.cat.symm.slotLeft s.apart.symm)⟩

variable (N : Stand r.v Z)

abbrev left := N.restrict s.lmem
abbrev right := N.restrict s.rmem

abbrev projL := proj (S := S) s.lmem
abbrev projR := proj (S := S) s.rmem

private lemma zone {A D : Badges} {L}
    (l : L ⊆ Z) (e : A.slots = L)
    {i} {x : r.poses A i} {z : r.poses D i} (hx : z.Projects x)
    (β : ℝ) (w : Depth S Z) :
    x ∈ (N.restrict l).zone i (β • proj l w) ↔
      ∀ (k : Z), k.val ∈ L → ∀ (h : k.val ∈ D.slots),
        z.pair ⟨k, h⟩ ∈ (N.atSlot k).zone i (Function.curry (β • w) k) := by
  constructor
  · intro a k hk hd
    rw [hx.pair ⟨k, e.ge hk⟩]
    exact a ⟨k, hk⟩ _
  · intro a k hk
    rw [← hx.pair ⟨k, hk⟩]
    exact a ⟨k, l k.2⟩ k.2 _

lemma jobs (β : I → ℝ) (w : Depth S Z) {i} {x : s.c.left.sites i} {y : s.c.right.sites i}
    {z : X.sites i} (hx : z.Projects x) (hy : z.Projects y) :
    ⟨i, z⟩ ∈ N.jobs r X.A β w ↔
      ⟨i, x⟩ ∈ (s.left N).jobs r s.c.left.A β (s.projL w) ∧
      ⟨i, y⟩ ∈ (s.right N).jobs r s.c.right.A β (s.projR w) := by
  constructor
  · rintro ⟨h, g⟩
    exact ⟨⟨hx.inside h s.c.cat.left, (zone N _ s.west hx ..).mpr fun k _ => g k⟩,
      ⟨hy.inside h s.c.cat.right, (zone N _ s.east hy ..).mpr fun k _ => g k⟩⟩
  · rintro ⟨⟨hl, gl⟩, hr, gr⟩
    constructor
    · intro b hb
      rcases Finset.mem_union.mp (s.c.cat.eq.ge hb) with h | h
      · exact hx.offset b h ▸ hl b h
      · exact hy.offset b h ▸ hr b h
    · intro k
      rcases Finset.mem_union.mp (s.eq.ge k.2) with h | h
      · exact (zone N s.lmem s.west hx _ _).mp gl k h
      · exact (zone N s.rmem s.east hy _ _).mp gr k h

end Yoke

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
