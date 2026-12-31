module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slots

/-!
# Stereo: stickers for arithmetic kernel readings

At a PIT station we will sometimes buy the pair-kernel cut using
just a positive stamp and positive steps. This file is the marker syntax.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open PIT Supply Filter

structure Sticker (I : Type) where
  bag : I → Tokens
  mark : I → Marker
  fare : Qty

variable {I : Type}

structure Sticker.Lit (a : Sticker I) (p : PIT.Station I) : Prop
    extends OrdMark p a.fare a.bag a.mark where
  forMark : ∀ᶠ i in p.U.f, (a.mark i).For p.F
  strip : ∀ᶠ i in p.U.f, Tokens.Steps (a.bag i \ (a.mark i).word)
  roleSpare : RoleSpare p.U a.bag

def Sticker.reindex {J : Type} (a : Sticker I) (g : J → I) : Sticker J :=
  ⟨a.bag ∘ g, a.mark ∘ g, a.fare⟩

def Sticker.onSlots (a : Sticker I) (S : Finset ℕ) : Sticker I :=
  ⟨Slots.words a.bag S, Slots.markers a.mark S, a.fare.onSlots S⟩

lemma Sticker.Lit.onSlots {a : Sticker I} {p}
    (h : a.Lit p) (k : p.Slotted) (S) : (a.onSlots S).Lit (p.onSlots S) where
  toOrdMark := h.toOrdMark.onSlots k S
  forMark := h.forMark.mono fun i hi => by
    change ((a.mark i).onSlots S).For (p.F.onSlots S)
    refine ⟨?_, hi.2.1, ?_⟩
    · rw [Face.slots_onSlots, ← hi.1]; rfl
    rw [Marker.word_onSlots]
    exact Slots.fits hi.2.2 _
  strip := h.strip.mono fun i hi t ht => hi t (by
    obtain ⟨hb,hm⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨h1,h2⟩ := Tokens.mem_onSlots.mp hb
    exact Finset.mem_sdiff.mpr ⟨h1, fun hw => hm (by
      change t ∈ ((a.mark i).onSlots S).word
      rw [Marker.word_onSlots]
      exact Tokens.mem_onSlots.mpr ⟨hw,h2⟩)⟩)
  roleSpare := by
    obtain ⟨f,hf,hb⟩ := h.roleSpare
    exact ⟨f,hf,hb.mono fun i hi t ht => hi t (Slots.subset _ _ ht)⟩

structure Twin where
  x : ℕ
  y : ℕ
  fx : Face
  fy : Face

abbrev Twin.face (t : Twin) : Face := t.fx ∪ t.fy

structure Twin.Good (t : Twin) : Prop where
  ne : t.x ≠ t.y
  left : t.fx.slots = {t.x}
  right : t.fy.slots = {t.y}

variable {t : Twin}

lemma Twin.Good.slots (h : t.Good) : t.face.slots = {t.x, t.y} :=
  calc
    _ = t.fx.slots ∪ t.fy.slots := Finset.image_union _ _
    _ = _ := by rw [h.left,h.right, Finset.singleton_union]

lemma Twin.Good.bisects (h : t.Good) {p : PIT.Station I} (e : p.F = t.face) :
    Bisects p {t.x} {t.y} :=
  ⟨by simpa using h.ne, by rw [e,h.slots, Finset.singleton_union]⟩

private lemma cutLeft {f g : Face} {x y : ℕ} (a : f.slots = {x})
    (b : g.slots = {y}) (n : x ≠ y) : Face.onSlots (f ∪ g) {x} = f := by
  ext c
  rw [Face.mem_onSlots, Finset.mem_union]
  have s (k : c ∈ f) : c.1 ∈ ({x} : Finset ℕ) :=
    a ▸ Finset.mem_image_of_mem Prod.fst k
  refine ⟨fun ⟨h,hx⟩ => ?_, fun h => ⟨.inl h, s h⟩⟩
  refine h.resolve_right fun hc => n ((Finset.mem_singleton.mp hx).symm.trans ?_)
  apply Finset.mem_singleton.mp
  rw [← b]
  exact Finset.mem_image_of_mem _ hc

lemma Twin.Good.fx (h : t.Good) : t.face.onSlots {t.x} = t.fx :=
  cutLeft h.left h.right h.ne

lemma Twin.Good.fy (h : t.Good) : t.face.onSlots {t.y} = t.fy := by
  rw [Twin.face, Finset.union_comm]
  exact cutLeft h.right h.left h.ne.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
