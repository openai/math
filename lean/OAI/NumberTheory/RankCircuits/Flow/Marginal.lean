module
public import OAI.NumberTheory.RankCircuits.Flow.Rebate

/-!
# Domination as a marginal
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow


namespace Deck
variable {F : Flow} {A B : Type}

/-- Deck form of Ctx.Dom: a support containment and entropy domination
even after independent spectator and arbitrary postprocessing. -/
structure Under (x y : Deck F A) : Prop where
  support : x.support ⊆ y.support
  joint (z : F.Ctx) {B : Type} (h : A → z.Ω → B) :
    ((x.prod (mk z 0 id)).push (Function.uncurry h)).ent ≤
      ((y.prod (mk z 0 id)).push (Function.uncurry h)).ent

variable {x y z : Deck F A}

@[refl] theorem Under.refl (x : Deck F A) : Under x x := ⟨subset_rfl,fun _ _ _ => le_rfl⟩

theorem Under.trans (h : Under x y) (k : Under y z) : Under x z :=
  ⟨h.support.trans k.support,fun d _ f => (h.joint d f).trans (k.joint d f)⟩

section
variable [Laws F]

theorem under_mk (c c' : F.Ctx) (s s') (f : c.Ω → A) (g : c'.Ω → A) :
    (mk c s f).Under (mk c' s' g) ↔ c.Dom f c' g := by
  constructor
  · intro h
    exact ⟨h.support, fun d _ k => by simpa only [prod_mk,push_mk,ent_mk] using! h.joint d k⟩
  · intro h
    exact ⟨h.1, fun d _ k => by rw [prod_mk,prod_mk,push_mk,push_mk,ent_mk,ent_mk]; exact h.2 d k⟩

theorem Under.le [AddCommGroup A] (h : Under x y) : x ≤ y := by
  obtain ⟨c,s,f,rfl⟩ := x.exists_mk
  obtain ⟨c',s',g,rfl⟩ := y.exists_mk
  rw [under_mk] at h
  exact mk_le h _ _

theorem Under.push (h : Under x y) (k : A → B) : (x.push k).Under (y.push k) := by
  obtain ⟨c,s,f,rfl⟩ := x.exists_mk
  obtain ⟨c',s',g,rfl⟩ := y.exists_mk
  rw [under_mk] at h
  rw [push_mk,push_mk,under_mk]
  exact ⟨by rw [Set.range_comp,Set.range_comp]; exact Set.image_mono h.1,
    fun d _ w => h.2 d (w ∘ k)⟩

theorem Under.map [AddCommGroup A] [AddCommGroup B] (h : Under x y) (f : A →+ B) :
    (x.map f).Under (y.map f) := h.push _

private theorem k_under [AddCommGroup A] [AddCommGroup B]
    (p : Packet F A) (f : A →+ B) {r : Request F} {ε}
    (g : Grade p.desk (f ∘ p.signal) r ε) :
    (g.kDeck p f).Under p.deck :=
  Under.push ((under_mk _ _ 0 0 _ _).mpr g.k_dom) p.signal

end

variable [Good F]

theorem pack_under (x : Deck F A) :
    ∃ p : Packet F A, p.deck.Under x ∧ p.deck.ent = x.ent := by
  obtain ⟨c,s,f,rfl⟩ := x.exists_mk
  obtain ⟨p,h,e,-⟩ := Good.pack c f
  rw [ent_mk]
  exact ⟨p,(under_mk ..).mpr h,p.ent_deck.trans e⟩

theorem kernel_under [AddCommGroup A] [AddCommGroup B] (x : Deck F A) (f : A →+ B) :
    ∃ k, Kernel x f k ∧ k.Under x := by
  obtain ⟨p,h,eq⟩ := x.pack_under
  obtain ⟨g⟩ := Good.grade p.desk (f ∘ p.signal) (.nil F) _ zero_lt_one
  have hk := g.k_kernel p f
  have u := (k_under p f g).trans h
  exact ⟨_,⟨u.le,hk.zero,eq.ge.trans
    (hk.size.trans (add_le_add_right (ent_mono (h.map f).le) _))⟩,u⟩

end Deck
end OAI.NumberTheory.RankCircuits.Flow
