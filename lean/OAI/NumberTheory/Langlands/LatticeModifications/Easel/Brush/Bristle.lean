module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Pigment
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Incidence

/-!
# Brush incidence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


open Finset

namespace Brush

variable {b c : Brush} {x y : Badge} {i j : ℕ}

lemma plus_inj (b : Brush) : Function.Injective (fun j => (b.plus j).badge) :=
  fun _ _ h => (Request.core.inj (Request.badge_injective h)).2.2.1

lemma minus_eq (b : Brush) {i k} {j l : ℕ} (hj : j < b.p.w) (hl : l < b.p.w)
    (e : (b.minus i j).badge = (b.minus k l).badge) : i = k ∧ j = l := by
  have p := (Request.core.inj (Request.badge_injective e)).2.2.1
  have x := congrArg (fun n => n % b.p.w.val) p
  rw [mul_comm i, mul_comm k, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hl] at x
  subst j
  exact ⟨Nat.eq_of_mul_eq_mul_right b.p.w.2 (Nat.add_right_cancel p),rfl⟩

lemma paid_ne (b : Brush) : b.paid.Nonempty :=
  ⟨_,mem_image_of_mem _ (mem_range.mpr (Nat.zero_lt_succ _))⟩

lemma grain_ne (b : Brush) (i : ℕ) : (b.grain i).Nonempty :=
  ⟨_,mem_image_of_mem _ (mem_range.mpr b.p.w.2)⟩

lemma grain_disjoint (b : Brush) (h : i ≠ j) : Disjoint (b.grain i) (b.grain j) := by
  refine disjoint_left.mpr ?_
  intro x g k
  obtain ⟨_,y,rfl⟩ := mem_image.mp g
  obtain ⟨_,z,e⟩ := mem_image.mp k
  exact h (b.minus_eq (mem_range.mp y) (mem_range.mp z) e.symm).1

lemma grain_inj (b : Brush) : Function.Injective b.grain := by
  intro i j e
  by_contra h
  obtain ⟨x,g⟩ := b.grain_ne i
  exact disjoint_left.mp (b.grain_disjoint h) g (by rwa [← e])

lemma paid_sub : b.paid ⊆ b.badges := subset_union_left

lemma grains_sub {G} (h : G ∈ b.grains) : G ⊆ b.badges :=
  fun _ g => mem_union_right _ (mem_biUnion.mpr ⟨_,h,g⟩)

lemma core (h : x ∈ b.badges) : ∃ p j q, x = (Request.core b.t p j b.col q).badge := by
  rcases mem_union.mp h with h|h
  · obtain ⟨_,_,rfl⟩ := mem_image.mp h
    exact ⟨_,_,_,rfl⟩
  obtain ⟨_,g,k⟩ := mem_biUnion.mp h
  obtain ⟨_,_,rfl⟩ := mem_image.mp g
  obtain ⟨_,_,rfl⟩ := mem_image.mp k
  exact ⟨_,_,_,rfl⟩

lemma token_eq (h : x ∈ b.badges) (k : x ∈ c.badges) : b.t = c.t := by
  obtain ⟨_,_,_,e⟩ := core h
  obtain ⟨_,_,_,f⟩ := core k
  exact (Request.core.inj (Request.badge_injective (e.symm.trans f))).1

lemma col_eq (h : x ∈ b.badges) : x.col = b.col := by
  obtain ⟨_,_,_,rfl⟩ := core h; rfl

lemma lane_eq (h : x ∈ b.badges) : x.lane = b.t.addr.lane := by
  obtain ⟨_,_,_,rfl⟩ := core h; rfl

lemma clean {G} (h : G ∈ b.grains) : Disjoint c.paid G := by
  refine disjoint_left.mpr ?_
  intro y g u
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  obtain ⟨_,_,rfl⟩ := mem_image.mp g
  obtain ⟨_,_,e⟩ := mem_image.mp u
  have := (Request.core.inj (Request.badge_injective e)).2.1
  omega

lemma fresh (h : b.t ≠ c.t) : Disjoint b.badges c.badges :=
  disjoint_left.mpr fun _ g k => h (token_eq g k)

lemma fresh_paid (h : b.t ≠ c.t) : Disjoint b.paid c.paid :=
  (fresh h).mono paid_sub paid_sub

lemma fresh_grains (h : b.t ≠ c.t) : Disjoint b.grains c.grains := by
  refine disjoint_left.mpr ?_
  intro G g k
  obtain ⟨i,_,rfl⟩ := mem_image.mp (show G ∈ b.grains from g)
  obtain ⟨_,u⟩ := b.grain_ne i
  exact disjoint_left.mp (fresh h) (grains_sub g u) (grains_sub k u)

end Brush

end OAI.NumberTheory.Langlands.LatticeModifications.Easel
