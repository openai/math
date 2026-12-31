module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.Ward
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.TraceAdds
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.SupportLaw

/-! # Retraction transfer at a ward -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
open CategoryTheory DG

variable {C : DGCat.{0}} {E : Type} [AddCommMonoid E] {m : E → Mark C}

theorem Ward.iso {a : Mark C} {x y} (w : a.Ward x) (i : x ≅ y) : a.Ward y := by
  have : IsIso (a.arrow x) := w
  suffices IsIso (i.hom ≫ a.arrow y) from IsIso.of_isIso_comp_left i.hom _
  rw [a.naturality]
  infer_instance

namespace Adds

variable (r : Adds m)
include r

theorem add {d e x} (s : (m d).Ward x) (t : (m e).Ward x) :
    (m (d+e)).Ward x := by
  obtain ⟨i,h⟩ := r d e x
  have : IsIso ((m d).arrow x) := s
  have : IsIso ((m e).arrow ((m d).obj x)) := t.iso (asIso ((m d).arrow x))
  suffices IsIso ((m (d+e)).arrow x ≫ i.hom) from IsIso.of_isIso_comp_right _ i.hom
  rw [h]
  infer_instance

theorem times {d x} (s : (m d).Ward x) (n : ℕ) :
    (m ((n+1) • d)).Ward x := by
  induction n with
  | zero => simpa
  | succ n h => rw [succ_nsmul]; exact r.add h s

private theorem split {d e x} (s : (m (d+e)).Ward x) :
    ∃ f, (m d).arrow x ≫ f = 𝟙 _ := by
  obtain ⟨i,h⟩ := r d e x
  have : IsIso ((m (d+e)).arrow x) := s
  exact ⟨(m e).arrow _ ≫ i.inv ≫ inv ((m (d+e)).arrow x), by
    rw [← Category.assoc, ← h, Category.assoc, i.hom_inv_id_assoc, IsIso.hom_inv_id]⟩

/-- If d is dominated by e, the Ward of e has mutual retractions along d. -/
theorem retract {d e} (h : Dom d e) {x} (s : (m e).Ward x) :
    (∃ f, (m d).arrow x ≫ f = 𝟙 _) ∧
      (∃ (f : (m d).obj x ⟶ x), ∃ g, f ≫ g = 𝟙 _) := by
  obtain ⟨n,c,k⟩ := h
  let z := c + e
  have hz : d + z = (n+1) • e := by rw [← add_assoc,k,succ_nsmul]
  have dw : (m (d+z)).Ward x := hz.symm ▸ r.times s n
  have zw : (m (z+d)).Ward x := add_comm d z ▸ dw
  refine ⟨r.split dw,?_⟩
  obtain ⟨b,t⟩ := r.split zw
  obtain ⟨i,_⟩ := r z d x
  have : IsIso ((m (z+d)).arrow x) := zw
  let j := asIso ((m (z+d)).arrow x) ≪≫ i
  exact ⟨(m d).h.map ((m z).arrow x) ≫ j.inv, j.hom ≫ (m d).h.map b, by
    rw [Category.assoc, j.inv_hom_id_assoc, ← Functor.map_comp,t,(m d).h.map_id]⟩

end Adds
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
