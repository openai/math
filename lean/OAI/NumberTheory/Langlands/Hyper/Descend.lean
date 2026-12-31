module

public import OAI.NumberTheory.Langlands.Hyper.Res
public import OAI.NumberTheory.Langlands.Hyper.Unit

/-!
# Descending through a resolution
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}
  {D : Sys k C}

/-- Elementwise form of the sheaf axiom. -/
structure IsSheaf (J : GrothendieckTopology C) (D : Sys k C) : Prop where
  glue {X} (S : Sieve X) (hs : S ∈ J X)
    (y : ∀ ⦃Y⦄ (f : Y ⟶ X), S f → D.obj Y)
    (comp : ∀ ⦃Y Z⦄ (f : Y ⟶ X) (h : S f) (g : Z ⟶ Y),
      D.res g (y f h) = y (g ≫ f) (S.downward_closed h g)) :
    ∃! x, ∀ ⦃Y⦄ (f : Y ⟶ X) h, D.res f x = y f h

lemma IsSheaf.sep (hD : IsSheaf J D) {X} {x y : D.obj X}
    (h : Loc J fun _ f => D.res f x = D.res f y) : x = y :=
  let ⟨S,hS,h⟩ := h
  (hD.glue S hS (fun _ f _ => D.res f y)
    (fun _ _ _ _ _ => (D.res_comp ..).symm)).unique h (fun _ _ _ => rfl)

namespace Res

variable (R : Res J L)


lemma descend (hD : IsSheaf J D) (f : R.toSys.Hom D)
    (h : ∀ X x, f.app X ((R.dg X).d x) = 0) :
    ∃ g : L.Hom D, ∀ X x, (R.dg X).d x = 0 → g.app X (R.ε.app X x) = f.app X x := by
  have eq X (x y : R.obj X) (dx : (R.dg X).d x = 0) (dy : (R.dg X).d y = 0)
      (e : R.ε.app X x = R.ε.app X y) : f.app X x = f.app X y := by
    apply hD.sep
    refine (R.acyclic (x-y) (by rw [map_sub,dx,dy,sub_self])
      (by rw [map_sub,e,sub_self])).mono ?_
    rintro Y u ⟨z,hz⟩
    rw [← sub_eq_zero, ← map_sub, ← map_sub, f.natural, ← hz, h]
  have val X (x : L.obj X) : ∃ d, ∀ {Y} (u : Y ⟶ X) y, (R.dg Y).d y = 0 →
      R.ε.app Y y = L.res u x → D.res u d = f.app Y y := by
    obtain ⟨S,hS,hy⟩ := R.surj x
    choose y dy ey using hy
    obtain ⟨d, hd, _⟩ := hD.glue S hS (fun Y u hu => f.app Y (y u hu))
      (fun _ _ _ _ _ => by
        rw [f.natural]
        refine eq _ _ _ (by rw [R.d_res, dy, map_zero]) (dy _ _) ?_
        rw [ε_res, ey, ey, L.res_comp])
    refine ⟨d, fun {Y} u z dz ez => hD.sep ?_⟩
    refine ⟨_, J.pullback_stable u hS, ?_⟩
    intro Z v hv
    rw [← D.res_comp, hd _ hv, f.natural]
    refine eq _ _ _ (dy _ _) (by rw [R.d_res,dz,map_zero]) ?_
    erw [ey,ε_res,ez,L.res_comp]
  choose g hg using val
  let l (X : C) : L.obj X →ₗ[k] D.obj X :=
    { toFun := g X
      map_add' := fun x y => by
        apply hD.sep
        refine ((R.surj x).and (R.surj y)).mono ?_
        rintro _ u ⟨⟨z,dz,ez⟩,⟨w,dw,ew⟩⟩
        rw [map_add, hg _ x u z dz ez, hg _ y u w dw ew, ← map_add]
        exact hg _ _ _ _ (by rw [map_add,dz,dw,add_zero]) (by rw [map_add,ez,ew,map_add])
      map_smul' := fun _ x => by
        apply hD.sep
        refine (R.surj x).mono ?_
        rintro _ u ⟨z,dz,ez⟩
        rw [RingHom.id_apply, map_smul, hg _ x u z dz ez, ← map_smul]
        exact hg _ _ _ _ (by rw [map_smul,dz,smul_zero]) (by rw [map_smul,ez,map_smul]) }
  have nat {Y X} (u : Y ⟶ X) (x) : D.res u (g X x) = g Y (L.res u x) := by
    apply hD.sep
    refine (R.surj (L.res u x)).mono ?_
    rintro _ v ⟨z,dz,ez⟩
    rw [← D.res_comp, hg _ _ v z dz ez]
    exact hg _ _ _ _ dz (by rw [ez,L.res_comp])
  refine ⟨Sys.Hom.mk l nat, fun X x dx => ?_⟩
  have t := hg X (R.ε.app X x) (𝟙 X) x dx (by rw [L.res_id]; rfl)
  rw [D.res_id] at t
  exact t

end Res

end OAI.NumberTheory.Langlands.Hyper
