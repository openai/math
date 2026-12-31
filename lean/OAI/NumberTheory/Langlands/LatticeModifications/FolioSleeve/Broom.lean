module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Pattern
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Brush.Bristle

/-!
# Multi-color stroke incidence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

open Finset Easel

lemma band_nonempty (t : Token) : (band t).Nonempty := by
  unfold band
  split
  · exact singleton_nonempty _
  · exact singleton_nonempty _
  · split
    · exact singleton_nonempty _
    · exact nonempty_iff_ne_empty.mpr ‹_›

namespace Stroke

variable {b b' : Stroke} {x : Badge} {c : Col} {i : ℕ}

lemma paid_ne (b : Stroke) : b.paid.Nonempty :=
  (band_nonempty _).biUnion (fun _ _ => Brush.paid_ne _)

lemma grain_ne (b : Stroke) (i : ℕ) : (b.grain i).Nonempty :=
  (band_nonempty _).biUnion (fun _ _ => Brush.grain_ne _ _)

lemma grain_disjoint {j} (b : Stroke) (h : i ≠ j) : Disjoint (b.grain i) (b.grain j) := by
  refine disjoint_left.mpr ?_
  intro y p q
  obtain ⟨c,_,p⟩ := mem_biUnion.mp p
  obtain ⟨c',_,q⟩ := mem_biUnion.mp q
  obtain ⟨_,_,r⟩ := mem_image.mp p
  obtain ⟨_,_,s⟩ := mem_image.mp q
  have : c = c' := congrArg Badge.col (r.trans s.symm)
  subst c'
  exact disjoint_left.mp (Brush.grain_disjoint _ h) p q

lemma grain_inj (b : Stroke) : Function.Injective b.grain := by
  intro i j e
  by_contra h
  obtain ⟨x,g⟩ := b.grain_ne i
  exact disjoint_left.mp (b.grain_disjoint h) g (by rwa [← e])

lemma paid_sub : b.paid ⊆ b.badges := subset_union_left

lemma grains_sub {G} (h : G ∈ b.grains) : G ⊆ b.badges :=
  fun _ g => mem_union_right _ (mem_biUnion.mpr ⟨_,h,g⟩)

lemma paid_core (h : x ∈ b.paid) :
    ∃ c ∈ band b.token, ∃ j q, x = (Request.core b.token 1 j c q).badge := by
  obtain ⟨_,k,h⟩ := mem_biUnion.mp h
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  exact ⟨_,k,_,_,rfl⟩

lemma grain_core (h : x ∈ b.grain i) :
    ∃ c ∈ band b.token, ∃ j q, x = (Request.core b.token 0 j c q).badge := by
  obtain ⟨_,k,h⟩ := mem_biUnion.mp h
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  exact ⟨_,k,_,_,rfl⟩

lemma core (h : x ∈ b.badges) :
    ∃ c ∈ band b.token, ∃ p j q, x = (Request.core b.token p j c q).badge := by
  rcases mem_union.mp h with h|h
  · obtain ⟨_,k,q⟩ := paid_core h
    exact ⟨_,k,_,q⟩
  obtain ⟨_,g,h⟩ := mem_biUnion.mp h
  obtain ⟨_,_,rfl⟩ := mem_image.mp g
  obtain ⟨_,k,q⟩ := grain_core h
  exact ⟨_,k,_,q⟩

lemma token_eq (h : x ∈ b.badges) (k : x ∈ b'.badges) : b.token = b'.token := by
  obtain ⟨_,_,_,_,_,e⟩ := core h
  obtain ⟨_,_,_,_,_,f⟩ := core k
  exact (Request.core.inj (Request.badge_injective (e.symm.trans f))).1

lemma col_mem (h : x ∈ b.badges) : x.col ∈ band b.token := by
  obtain ⟨_,k,_,_,_,rfl⟩ := core h
  exact k

lemma lane_eq (h : x ∈ b.badges) : x.lane = b.token.addr.lane := by
  obtain ⟨_,_,_,_,_,rfl⟩ := core h; rfl

lemma clean {G} (h : G ∈ b.grains) : Disjoint b'.paid G := by
  refine disjoint_left.mpr ?_
  intro y g u
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  obtain ⟨_,_,_,_,e⟩ := paid_core g
  obtain ⟨_,_,_,_,f⟩ := grain_core u
  have := (Request.core.inj (Request.badge_injective (e.symm.trans f))).2.1
  omega

lemma fresh (h : b.token ≠ b'.token) : Disjoint b.badges b'.badges :=
  disjoint_left.mpr fun _ g k => h (token_eq g k)

lemma fresh_grains (h : b.token ≠ b'.token) : Disjoint b.grains b'.grains := by
  refine disjoint_left.mpr ?_
  intro G g k
  obtain ⟨i,_,rfl⟩ := mem_image.mp (show G ∈ b.grains from g)
  obtain ⟨_,u⟩ := b.grain_ne i
  exact disjoint_left.mp (fresh h) (grains_sub g u) (grains_sub k u)

end Stroke
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
