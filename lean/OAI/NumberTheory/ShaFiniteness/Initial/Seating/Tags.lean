module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Plant
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Run

/-!
# Numbering the retained seats
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting

open OAI.NumberTheory.RankCircuits Square Gate Gems FQ NSA Growth HX ScaleSeq
set_option synthInstance.maxSize 4096
open scoped Performance

open NumberField
open scoped Classical

lemma Scenery.mass_tag {I : Type} [Fintype I] [Nonempty I] (s : Scenery)
    {p} (hp : p ∈ s.primes) (e : I → FinEmb s.K p) (he : Function.Bijective e) (i) :
    (∑ _v ∈ (s.group p).filter
      (fun v => Function.invFun (s.emb hp ∘ e) v = i), DeskTheory.wt s.K) * Fintype.card I = 1 := by
  have h := Function.leftInverse_invFun ((s.emb hp).injective.comp he.1)
  have ha (i) : Function.invFun (s.emb hp ∘ e) (s.emb hp (e i)) = i := h i
  have ha' : (s.group p).filter
      (fun v => Function.invFun (s.emb hp ∘ e) v = i) = {s.emb hp (e i)} := by
    ext v
    simp only [s.group_eq hp, Finset.mem_filter, Finset.mem_map, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨w,_,rfl⟩,eq⟩
      obtain ⟨j,rfl⟩ := he.2 w
      rw [ha] at eq; rw [eq]
    · rintro rfl
      exact ⟨⟨_, Finset.mem_univ _, rfl⟩,ha _⟩
  rw [ha',Finset.sum_singleton,Fintype.card_of_bijective he]
  simp [DeskTheory.wt, FinEmb, Embeddings.card, Module.finrank_pos.ne']

namespace Run

set_option allowUnsafeReducibility true in
attribute [local reducible] snapshot sceneOf

variable (z : Run) {p : HPrime} (hp : z.cfg.Has p)
    {I : Type} [Nonempty I] (e : fixed I ⟶ᵢ z.cfg.k.fin p)

@[internal] def seatTag : z.feed.loc ⟶ᵢ fixed I :=
  ℙᵖ(Function.invFun (P.emb hp ∘ e))

lemma seatTag_admit [Fintype I] (he : ★(Function.Bijective e)) :
    Plant.Admits (z.label z.v p) (z.seatTag hp e) := by
  pstd with hp he
  exact P.mass_tag hp e he

end Run
end OAI.NumberTheory.EllipticRank.Casting
