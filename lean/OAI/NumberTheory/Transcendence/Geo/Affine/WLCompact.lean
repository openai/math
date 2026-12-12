module

public import OAI.NumberTheory.Transcendence.Geo.Affine.WeakLefschetz
public import OAI.NumberTheory.Transcendence.Geo.Betti.PDContract
public import OAI.NumberTheory.Transcendence.Geo.Betti.PD
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
import OAI.NumberTheory.Transcendence.Geo.PD.CompactPair

/-! # Compact weak Lefschetz and contractible opens from Poincaré duality
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Betti WeakLefschetz

theorem Betti.PDContract.assemblyStep [Poincare] [AnRegular] : PDContract := by
  intro K _ s X D U f j d h _ i
  have p := h.compactPair (Sp.pt s)
  exact ⟨p.finite_rel ℚ (X.mvFinite _) (D.mvFinite _) i,
    p.finrank_contractible ℚ (X.mvFinite _) (D.mvFinite _) i⟩

theorem WeakLefschetz.Compact.assemblyStep [Poincare] [AnRegular] :
    Affine → Compact := by
  intro aff K _ s X D U _ f j d h i hi
  have := h.smooth
  have := aff s U (2*d-i) (fun x => by rw [h.dim]; omega)
  have p := h.compactPair (Sp.pt s)
  have := p.finite_rel ℚ (X.mvFinite _) (D.mvFinite _) i
  rw [← Module.finrank_zero_iff (R := ℚ),
    ← p.finrank_dual ℚ (X.mvFinite _) (D.mvFinite _) (sub_add_cancel (2*(d:ℤ)) i)]
  exact Module.finrank_zero_of_subsingleton

end OAI.NumberTheory.Transcendence
