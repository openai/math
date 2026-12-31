module

public import OAI.NumberTheory.Langlands.MoveFinite
public import OAI.NumberTheory.Langlands.LocalWeil.MapDegree
import OAI.NumberTheory.Langlands.SecondCountable
import OAI.NumberTheory.Langlands.MotionArc.ArcProperties
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Projection to Weil groups
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open WeilDegree

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [FullLocalBasic K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

namespace Prolong

variable {v : FinPlace F} (P : Prolong K ι v)

lemma deg_proj (x) : deg (P.proj x) = deg x := by
  rw [LocalWeil.deg_eq, P.degree_proj]; rfl

lemma q_proj : q (LocalWeil v.Comp) = q P.W := by
  rw [P.q_eq, ← v.resCard_comp]
  rfl

theorem compatible_proj : Compatible P.proj.toMonoidHom :=
  ⟨P.proj.continuous, 1, by rw [pow_one,P.q_proj],
    fun _ => by rw [Nat.cast_one, one_mul]; exact P.deg_proj _⟩

end Prolong

namespace LocalArc

open Langlands

variable [FullLocalMoveFinite K]
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {v : FinPlace F} {P : Prolong K ι v}
  {w : FinPlace E} {Q : Prolong K ι' w}
  (b : LocalArc P Q)

lemma proj_mapW (x) :
    P.proj (b.mapW x) = LocalWeil.map b.g b.continuous (Q.proj x) := by
  apply LocalWeil.injective_toGalois
  apply P.loc.galMap_injective_local
  have := congrArg (ZF.gal K ι) (b.locW_mapW x)
  rw [Prolong.locW_apply, Prolong.gal_locFin, b.a.gal_map,
      Prolong.locW_apply, Prolong.gal_locFin] at this
  rw [this, LocalWeil.toGalois_map,
      ← ClosureHom.comp_galMap_apply, ← b.square, ClosureHom.comp_galMap_apply]

theorem range_mapW :
    b.mapW.toMonoidHom.range =
      (LocalWeil.map b.g b.continuous).toMonoidHom.range.comap P.proj.toMonoidHom := by
  ext x
  change x ∈ Set.range b.mapW ↔ P.proj x ∈ Set.range (LocalWeil.map b.g b.continuous)
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨_,(b.proj_mapW y).symm⟩
  · rintro ⟨y,hy⟩
    rw [b.mem_range_mapW, b.a.mem_range_map, Prolong.locW_apply, Prolong.gal_locFin,
        ← hy, LocalWeil.toGalois_map, ← ClosureHom.comp_galMap_apply, b.square,
        ClosureHom.comp_galMap_apply]
    exact Set.mem_range_self _

theorem index_mapW :
    b.mapW.toMonoidHom.range.index = b.g.base.degree := by
  rw [b.range_mapW, Subgroup.index_comap_of_surjective, LocalWeil.index_map]
  exact P.proj_surjective

lemma deg_mapW (x) : deg (b.mapW x) = resDegree v.Comp w.Comp * deg x := by
  rw [← P.deg_proj, b.proj_mapW, LocalWeil.deg_map, Q.deg_proj]

theorem compatible_mapW : Compatible b.mapW.toMonoidHom := by
  refine ⟨b.mapW.continuous, _, ?_, b.deg_mapW⟩
  rw [← P.q_proj, ← Q.q_proj, (LocalWeil.compatible_map b.g b.continuous).q_eq,
      LocalWeil.compatible_map_d]

lemma compatible_mapW_d : b.compatible_mapW.d = resDegree v.Comp w.Comp := by
  have h := b.compatible_mapW.deg_eq (frob _)
  change deg (b.mapW _) = _ at h
  rw [b.deg_mapW, deg_frob, mul_one, mul_one] at h
  exact_mod_cast h.symm

variable {L : Type} [Field L] [NumberField L]
  {ι'' : ClosureHom ℚ L} {u : FinPlace L} {R : Prolong K ι'' u}
  (c : LocalArc Q R)

@[simp] lemma id_mapW : (id P).mapW = .id _ := by
  ext x
  apply P.locW_injective
  simp [locW_mapW]

lemma comp_mapW : (c.comp b).mapW = b.mapW.comp c.mapW := by
  ext x
  apply P.locW_injective
  simp [locW_mapW, MotionArc.comp_map]

@[simp] lemma id_mapFin : (id P).mapFin = .id _ := by
  apply ContinuousMonoidHom.ext
  intro x
  rw [mapFin_apply, id_mapW]
  rfl

lemma comp_mapFin : (c.comp b).mapFin = b.mapFin.comp c.mapFin := by
  apply ContinuousMonoidHom.ext
  intro x
  rw [mapFin_apply, comp_mapW]
  rfl

end LocalArc
end OAI.NumberTheory.Langlands
