module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Pencil
public import OAI.NumberTheory.Langlands.Probe.Shape
import OAI.NumberTheory.Langlands.Cube.Triangle
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.TriCat.StableOrth
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open DG _root_.CategoryTheory Limits

namespace Cube

theorem isZero_tot_of_isIso_link {n : ℕ} {C : Type*} [Category.{0} C]
    [Preadditive C] [Linear ℚ C]
    (X : Vtx (n+1) ⥤ C) (i : Fin (n+1))
    (h : ∀ s, IsIso (X.map ((link i).app s))) :
    IsZero (tot X) := by
  have : IsIso (Functor.whiskerRight (link i) X) := by
    have : ∀ s, IsIso ((Functor.whiskerRight (link i) X).app s) := h
    exact NatIso.isIso_of_isIso_app _
  obtain ⟨_,t⟩ := tri i X
  exact (TriCat.tri.iso₁_iff (C := (cpx C).triCat) t).mp (by infer_instance)

end Cube

namespace Probe

variable {ι G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private theorem constMono {d : ι → ℕ} {x y : ι → G} (m : Monom d x y) (h : x = y) :
    IsIso m.edge := by
  subst y
  rw [show m = Monom.id d x from Subsingleton.elim .., Monom.edge_id]
  infer_instance

theorem isZero_koszul_zero (d : ι → ℕ) (x : ι → G) (i) :
    IsZero (ks d x i (le_refl 0)) :=
  Cube.isZero_tot_of_isIso_link _ 0 (fun _ => constMono _ (by
    simp [Koszul.level,Koszul.weight]))

end Probe

namespace LatticeModifications.Test

open Probe

variable {ι σ : Type} (S : Test ι) {d : σ → ℕ}

theorem null_koszul_zero (F : Line ℚ d ⥤ S.Packet) [F.Additive] (x i) :
    S.null (Cube.tot (koszul d x i (le_refl 0) ⋙ F)) := by
  rw [← Cube.map_tot]
  exact S.thick_null.toStable.via_zero ((cpx.map F).h.map_isZero (isZero_koszul_zero ..))

variable {S} [Finite σ] {s : Lab.Stencil σ ι} (P : S.Pencil d s) [RoofLaw]

namespace Pencil

/-- Associated probe. -/
@[instance_reducible]
def probe : Diag (shape ℚ d) S.T :=
  ofKS P.view (fun x i _ => P.isZero_koszul x i)

theorem lines_probe : lines P.probe = P.f ⋙ S.gen := by
  rw [probe,lines_ofKS,view,DGCat.Obj.comp_h,Strict.enh_h,← Functor.assoc,
    cpx.ι_map,Functor.assoc,gen]

theorem probe_ob (x) : P.probe.ob (corner d x) = S.gen.obj (P.f.obj (bundle d x)) := by
  rw [← lines_obj,lines_probe,Functor.comp_obj]

end Pencil
end LatticeModifications.Test
end OAI.NumberTheory.Langlands
