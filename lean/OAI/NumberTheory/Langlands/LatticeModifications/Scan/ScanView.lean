module
public import OAI.NumberTheory.Langlands.LatticeModifications.Scan

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Scan

open CategoryTheory DG
variable {C A T D : Type*} [Category* C] [Category* A] [Category* T]
  [Category* D] {G : Graph} {x : G.Rep C} {R : Roll G T A}

@[expose] def send (s : Scan x R) (F : A ⥤ D) : Scan x (R.post F) where
  sees t f g := ∃ a, s.sees t f a ∧ F.map a = g

lemma Detects.send [Preadditive C] [Preadditive A] [Preadditive D]
    {s : Scan x R} {l : Filter T} (h : s.Detects l)
    (F : A ⥤ D) [F.Additive] [F.Faithful] [F.ReflectsIsomorphisms] :
    (s.send F).Detects l where
  live := h.live
  refl hx := ⟨_, h.refl hx, F.map_id _⟩
  stroke e _ hx hy := ⟨_, h.stroke e hx hy, rfl⟩
  zero hx hy := ⟨_, h.zero hx hy, F.map_zero _ _⟩
  add := by rintro _ _ _ _ _ _ _ ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩; exact ⟨_, h.add ha hb, F.map_add ..⟩
  seq := by rintro _ _ _ _ _ _ _ _ ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩; exact ⟨_, h.seq ha hb, F.map_comp ..⟩

  inv := by
    rintro _ _ _ f a ⟨g, hg, p⟩
    have : IsIso (F.map g) := p ▸ inferInstanceAs (IsIso a.hom)
    have := isIso_of_reflects_iso g F
    refine ⟨inv g, h.inv (a := asIso g) hg, ?_⟩
    rw [F.map_inv]
    exact IsIso.inv_eq_of_hom_inv_id (by rw [p]; exact a.hom_inv_id)
  eq H := h.eq (H.mono fun t => by
    rintro ⟨_, ⟨a, ha, p⟩, ⟨b, hb, q⟩⟩
    cases F.map_injective (p.trans q.symm)
    exact ⟨_, ha, hb⟩)
  iso H := h.iso (H.mono fun t => by
    rintro ⟨_, ⟨a, ha, rfl⟩, e⟩
    have : IsIso (F.map a) := e
    exact ⟨_, ha, isIso_of_reflects_iso a F⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Scan
