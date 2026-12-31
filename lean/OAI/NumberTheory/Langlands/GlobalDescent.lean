module

public import OAI.NumberTheory.Langlands.CFT.Act
public import OAI.NumberTheory.Langlands.CFT.World.System
import OAI.NumberTheory.Langlands.CFT.ShortExact.Exact
import OAI.NumberTheory.Langlands.CFT.World.Tower
import OAI.NumberTheory.Langlands.CFT.Hilbert90
import OAI.NumberTheory.Langlands.CFT.DecompGal
import OAI.NumberTheory.Langlands.OpenNumberField
import OAI.NumberTheory.Langlands.RingHom.Continuous
import OAI.NumberTheory.Langlands.PlacesFrobenius
import OAI.NumberTheory.Langlands.LocalGalois
import OAI.NumberTheory.Langlands.RestrictedProduct.Fiber

/-!
# Galois descent of idèle classes

Adèles and idèles satisfy Galois descent by the local-global Galois
correspondence. Hilbert 90 then yields descent for idèle classes.
We set up the global coefficient system.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Langlands

open Function Langlands.CFT

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {f : K →+* L}

namespace CFT.Global

structure FieldObj where
  F : Type
  [field : Field F]
  [nf : NumberField F]

attribute [instance] FieldObj.field FieldObj.nf

def world : World where
  Obj := FieldObj
  F := FieldObj.F
  valid _ := True
  valid_id _ := trivial
  valid_comp _ _ := trivial
  over _ _ := trivial
  finite {K L} {f} _ := by
    let := f.toAlgebra
    exact inferInstanceAs (Module.Finite K.F L.F)
  complete {K} {L} _ f fin := by
    let := f.toAlgebra
    have : Module.Finite K.F L := fin
    have := NumberField.of_module_finite K.F L
    exact ⟨⟨L⟩, RingEquiv.refl L, trivial⟩

instance (K : world.Obj) : NumberField (world.F K) :=
  FieldObj.nf K

abbrev obj (K : Type) [Field K] [NumberField K] : world.Obj :=
  ⟨K⟩

abbrev emb (f : K →+* L) : World.Emb (obj K) (obj L) :=
  ⟨f, trivial⟩

theorem overextension (f : K →+* L) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (j : L →+* M), (j.comp f).IsGalois := by
  obtain ⟨M, u, j, _, hu, rfl, -⟩ := World.common (emb f) (emb f)
  exact ⟨world.F M, inferInstance, inferInstance, j.hom, hu⟩

end CFT.Global

theorem Place.gal_transitive (hf : f.IsGalois) {w w' : Place L}
    (h : w.restrict f = w'.restrict f) :
    ∃ g : f.Gal, w.restrict g.toRingHom = w' := by
  let := f.toAlgebra
  have : IsGalois K L := hf
  obtain ⟨g, hg⟩ := Place.exists_smul_eq (K := K) h
  exact ⟨g.symm, hg⟩

namespace Adele

theorem map_fixed (g : f.Gal) (x : Adele K) :
    map g.toRingHom (map f x) = map f x := by
  rw [← map_comp, show g.toRingHom.comp f = f from RingHom.ext g.fix]

private theorem exists_local (hf : f.IsGalois) (x : Adele L)
    (hx : ∀ g : f.Gal, map g.toRingHom x = x)
    {v : Place K} {w : Place L} (h : w.restrict f = v) :
    ∃ y, Place.map f h y = x w := by
  let := (Place.map f h).toAlgebra
  have : IsGalois v.Comp w.Comp := Place.isGalois_map hf h
  have : FiniteDimensional v.Comp w.Comp :=
    RingHom.finite_of_continuous_local _ (Place.continuous_map f h)
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F := v.Comp) _).mpr
  intro g
  have he := DFunLike.congr_fun (hx (decompGal hf h g)) w
  erw [map_apply _ (restrict_decompGal hf h g), map_decompGal] at he
  exact he

open Filter in
theorem descent (hf : f.IsGalois) (x : Adele L)
    (hx : ∀ g : f.Gal, map g.toRingHom x = x) :
    ∃ y, map f y = x := by
  choose w hw using (show ∀ v, ∃ w, Place.restrict w f = v from Place.restrict_surjective f)
  choose y hy using fun v => exists_local hf x hx (hw v)
  have hy' : ∀ᶠ v in cofinite, y v ∈ v.ring := by
    filter_upwards [RestrictedProduct.eventually_fiber (fun u => u.restrict f) x.eventually]
      with v hv
    rw [← Place.map_mem_ring f (hw v), hy]
    exact hv ⟨_, hw v⟩
  let z : Adele K := ⟨y, hy'⟩
  have hz (v) : map f z (w v) = x (w v) := by
    rw [map_apply _ (hw v)]; exact hy v
  refine ⟨z, DFunLike.ext _ _ fun u => ?_⟩
  obtain ⟨g, hg⟩ := Place.gal_transitive hf (hw (u.restrict f)).symm
  rw [← map_fixed g z, ← hx g, map_apply _ hg, map_apply _ hg, hz]

end Adele

theorem Idele.descent (hf : f.IsGalois) (x : Idele L)
    (hx : ∀ g : f.Gal, map g.toRingHom x = x) :
    ∃ y, map f y = x := by
  obtain ⟨y, hy⟩ := Adele.descent hf x.val (fun g => by rw [← map_val, hx])
  obtain ⟨z, hz⟩ := Adele.descent hf (x⁻¹).val (fun g => by rw [← map_val, map_inv, hx])
  have h : y * z = 1 := by
    apply Adele.map_injective f
    rw [map_mul, hy, hz, map_one, Units.mul_inv]
  let t : Idele K := ⟨y, z, h, (mul_comm _ _).trans h⟩
  exact ⟨t, Units.ext ((map_val f t).trans hy)⟩

omit [NumberField K] in
private theorem principal_exact (f : K →+* L) :
    ShortExact (unitAct f) (ideleAct f) (classAct f)
      (Idele.principal L) (IdeleClass.mk L).toMonoidHom where
  equivariant_i := principal_equivariant f
  equivariant_p := class_equivariant f
  injective := Idele.principal_injective L
  surjective := IdeleClass.mk_surjective L
  exact := IdeleClass.mk_eq_one

namespace IdeleClass

theorem descent (hf : f.IsGalois) (x : IdeleClass L)
    (hx : ∀ g : f.Gal, map g.toRingHom x = x) :
    ∃ y, map f y = x := by
  obtain ⟨z, hz, hz'⟩ := (principal_exact f).lift_invariant
    (hilbert90 f.finite_of_numberField) x hx
  obtain ⟨y, rfl⟩ := Idele.descent hf z hz'
  exact ⟨mk K y, (map_mk ..).trans hz⟩

private theorem injective_galois (hf : f.IsGalois) : Injective (map f) := by
  refine (injective_iff_map_eq_one _).mpr fun x hx => ?_
  obtain ⟨x, rfl⟩ := mk_surjective K x
  rw [map_mk, mk_eq_one] at hx
  obtain ⟨a, ha⟩ := hx
  have h (g : f.Gal) : unitAct f g a = a := by
    apply Idele.principal_injective L
    have he : Idele.principal L (unitAct f g a) = _ := principal_equivariant f g a
    rw [he, ha, ideleAct_map]
  obtain ⟨b, rfl⟩ := (unit_invariants hf f.finite_of_numberField a).mpr h
  exact (mk_eq_one ..).mpr ⟨b, Idele.map_injective f ((Idele.map_principal ..).trans ha)⟩

theorem map_injective (f : K →+* L) : Injective (map f) := by
  obtain ⟨M, _, _, j, hj⟩ := Global.overextension f
  intro x y h
  apply injective_galois hj
  rw [map_comp, map_comp, h]

end IdeleClass

namespace CFT

omit [NumberField K] in
theorem toClass_brIdele (z : Br f) : toClass f (brIdele f z) = 1 :=
  (principal_exact f).H2_comp z

omit [NumberField K] in
theorem brIdele_injective (h : VanH1 (classAct f)) : Injective (brIdele f) :=
  (principal_exact f).H2_injective h

namespace Global

/-- Idèle-class coefficients. -/
def system : world.System where
  C K := IdeleClass (world.F K)
  map f := (IdeleClass.map f.hom).toMonoidHom
  map_id x := IdeleClass.map_id x
  map_comp f g := IdeleClass.map_comp g.hom f.hom
  injective f := IdeleClass.map_injective f.hom
  descent _ hf := IdeleClass.descent hf

theorem act_eq (f : K →+* L) :
    system.act (emb f) = classAct f := rfl

end Global
end CFT
end OAI.NumberTheory.Langlands
