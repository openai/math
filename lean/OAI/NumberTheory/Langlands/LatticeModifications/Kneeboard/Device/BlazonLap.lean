module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Device.Blazon
import OAI.NumberTheory.Langlands.DG.DGCat.Oct

/-!
# The octahedral discrepancy
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Device

open _root_.CategoryTheory Limits DG DGCat


variable {E : DGCat.{0}} [Stable E] {D : Device E} {x y z w : D.Cell}

/-- Check a joint equality on the second vertex Y of a triangle.
The discrepancy factors through L(X)[1] by the factorization axiom,
hence vanishes under an orthogonality hypothesis. -/
lemma checkJoint {f : x.X ⟶ y.X} {i : y.X ⟶ w.X} (t : E.Tri f i)
    (hi : Joint y w i)
    (noext : ∀ u : D.M.S.obj (D.L.h.obj x.X) ⟶ D.R.h.obj z.X, u = 0)
    (g : w.X ⟶ z.X) (h : Joint y z (i ≫ g)) :
    Joint w z g := by
  obtain ⟨_, t⟩ := t.full
  rw [Joint, ← sub_eq_zero]
  have hh : D.L.h.map i ≫ (D.L.h.map g ≫ z.slide.hom - w.slide.hom ≫ D.R.h.map g) = 0 := by
    rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc, hi, Category.assoc y.slide.hom,
      ← Functor.map_comp, ← Functor.map_comp, h, sub_self]
  obtain ⟨u, hu⟩ := (D.L.fullTri t).factor _ hh
  rw [← hu, noext u, comp_zero]

lemma viaOct {U V : Tariff E} {k : ℕ} {f : x.X ⟶ y.X} {g : y.X ⟶ z.X}
    (hf : Joint x y f) (hg : Joint y z g) (h : f ≫ g = 0)
    (noext : ∀ u : D.M.S.obj (D.L.h.obj x.X) ⟶ D.R.h.obj z.X, u = 0)
    (cf : U.Cost k f) (cg : V.Cost k g) :
    Assembles U V k ((x.post 1).pair z) := by
  obtain ⟨w, i, p, t, hi, hp⟩ := hf.fullCone
  obtain ⟨_, _, _, t', -⟩ := hg.fullCone
  have t₀ := full_zero x.X z.X
  rw [← h] at t₀
  obtain ⟨a, b, t₃, ha, ha', -⟩ := t.octahedral t' t₀
  refine ⟨w, a, ?_, cf t.tri, V.via t₃.tri (cg t'.tri)⟩
  have h₁ : Joint w (x.post 1) (a ≫ biprod.fst) := ha'.symm ▸ hp
  have h₂ : Joint w z (a ≫ biprod.snd) := checkJoint t.tri hi noext _ (by
    rw [← Category.assoc, ← ha, Category.assoc, biprod.inr_snd, Category.comp_id]
    exact hg)
  have he : biprod.lift (a ≫ biprod.fst) (a ≫ biprod.snd) = a := by ext <;> simp
  exact he ▸ h₁.lift h₂

end OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Device
