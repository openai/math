module

public import OAI.NumberTheory.ShaAV.Smooth.DirsAff
public import OAI.NumberTheory.ShaAV.Smooth.ParamsLinear
public import OAI.NumberTheory.ShaAV.Inf.Group

/-!
# Translation and tangent dimension
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV
namespace PV.Inf

variable {X : AV} {σ : Type*} [Fintype σ]

lemma linearIndependent_dirs_translate (p : X.Inf (MultiDual σ)) (z : X) :
    LinearIndependent ℂ (X.lift z + p).dirs ↔ LinearIndependent ℂ p.dirs := by
  rw [← dirsAff_lead, ← dirsAff_lead p,
    linearIndependent_dirsAff_iff _ (by simp), p.linearIndependent_dirsAff_iff (by simp)]
  simp

lemma linearIndependent_velocity_translate (ξ : X.Arc σ) (z : X) :
    LinearIndependent ℂ (X.lift z + ξ).velocity ↔ LinearIndependent ℂ ξ.velocity := by
  rw [← dirs_map_trunc, ← dirs_map_trunc ξ, add_map, lift_map,
    linearIndependent_dirs_translate]

end PV.Inf

namespace AV

lemma finrank_tangent_le (X : AV) {x y : X} {i j : X.ι}
    (hi : X.coord x i ≠ 0) (hj : X.coord y j ≠ 0) :
    Module.finrank ℂ (X.tangent x i) ≤ Module.finrank ℂ (X.tangent y j) := by
  let b := Module.finBasis ℂ (X.tangent x i)
  obtain ⟨p, hp, hd⟩ := PV.Inf.exists_dirsAff hi (fun k => (b k).property)
  have hind : LinearIndependent ℂ p.dirs := by
    rw [p.linearIndependent_dirs_iff (i := i) (by rwa [hp]), hd]
    exact b.linearIndependent.map' (X.tangent x i).subtype (by simp)
  let q := X.lift (y - x) + p
  have hq : q.base = y := by
    change y - x + p.base = y
    rw [hp, sub_add_cancel]
  have hj' : X.coord q.base j ≠ 0 := by rwa [hq]
  let w := fun k => (⟨q.dirsAff j k, q.dirsAff_mem_tangent hj' k⟩ : X.tangent q.base j)
  have hw : LinearIndependent ℂ w :=
    .of_comp (X.tangent q.base j).subtype ((q.linearIndependent_dirs_iff hj').mp
      ((p.linearIndependent_dirs_translate _).mpr hind))
  rw [← hq]
  simpa only [Fintype.card_fin] using hw.fintype_card_le_finrank

lemma tangent_dimension (X : AV) {x : X} {i : X.ι} (hi : X.coord x i ≠ 0) :
    Module.finrank ℂ (X.tangent x i) = X.g := by
  have hj : X.coord 0 X.den ≠ 0 := by simp
  exact le_antisymm (X.finrank_tangent_le hi hj) (X.finrank_tangent_le hj hi)

end AV
end SAV
