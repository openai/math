module

public import OAI.NumberTheory.Langlands.WeilAtlas.Pin.Reciprocity
public import OAI.NumberTheory.Langlands.CFT.GlobalAPI
public import OAI.NumberTheory.Langlands.TraceNorm
public import OAI.NumberTheory.Langlands.AdeleSplit
public import OAI.NumberTheory.Langlands.AdeleDiscrete
public import OAI.NumberTheory.Langlands.AdeleMeasurableSpace
public import OAI.NumberTheory.Langlands.GaloisLevel
public import OAI.NumberTheory.Langlands.AlgClosure.Countable

import OAI.NumberTheory.Langlands.GlobalDescent
import OAI.NumberTheory.Langlands.NormModulus
import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness
import OAI.NumberTheory.Langlands.RingHom.ExplicitNorm

/-!
# Global Weil formation
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open Langlands

open Langlands.WeilAtlas Langlands.CFT

structure Obj where
  carrier : Type
  [field : Field carrier]
  [numberField : NumberField carrier]

instance : CoeSort Obj Type := ⟨Obj.carrier⟩
attribute [instance] Obj.field Obj.numberField

abbrev site : Site where
  Obj := Obj
  carrier := Obj.carrier
  good _ := True
  id _ := trivial
  comp_iff _ _ := Iff.rfl
  finite _ := RingHom.finite_of_numberField _
  open_extension K H op := by
    obtain ⟨l,h⟩ := NFLevel.exists_level H op
    exact ⟨{carrier := l.K},l.emb,trivial,h⟩

abbrev GObj := site.Obj

abbrev pack (K : Type) [Field K] [NumberField K] : GObj := { carrier := K }

abbrev arrow {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : ClosureHom K L) : Arrow (pack K) (pack L) := ⟨f,trivial⟩

section

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]

theorem norm_proper (f : K →+* L) : IsProperMap (IdeleClass.norm f) := by
  apply isProperMap_of_comp_of_t2 (show Continuous (IdeleClass.norm f) by fun_prop)
    (show Continuous (IdeleClass.time K) by fun_prop)
  rw [show _ ∘ _ = _ from funext (IdeleClass.time_norm f)]
  exact IdeleClass.isProperMap_time L

theorem emb_map (f : K →+* L) : IsClosedEmbedding (IdeleClass.map f) := by
  have pos : (f.degree : ℝ) ≠ 0 := by exact_mod_cast f.finite_of_numberField.degree_pos.ne'
  let t (x : IdeleClass L) : Multiplicative ℝ :=
    .ofAdd ((IdeleClass.time L x).toAdd / f.degree)
  have ct : Continuous t :=
    (show Continuous (fun x => (IdeleClass.time L x).toAdd) from
      (IdeleClass.time L).continuous).div_const _
  have h : t ∘ IdeleClass.map f = IdeleClass.time K := by
    ext x
    change (IdeleClass.time L _).toAdd / _ = _
    rw [IdeleClass.time_map, toAdd_pow, nsmul_eq_mul, mul_div_cancel_left₀ _ pos]
  have prop : IsProperMap (IdeleClass.map f) :=
    isProperMap_of_comp_of_t2 (by fun_prop) ct (h.symm ▸ IdeleClass.isProperMap_time K)
  rw [IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap]
  exact ⟨prop.continuous, IdeleClass.map_injective f, prop.isClosedMap⟩

theorem norm_product {f : K →+* L} {g : K →+* M} [Fintype (Exts f g)]
    (hg : g.IsGalois) (e : Exts f g) (x) :
    IdeleClass.map g (IdeleClass.norm f x) =
      ∏ e : Exts f g, IdeleClass.map e.val x := by
  apply IdeleClass.map_norm_of_prod
  apply RingHom.algebraNorm_emb g f.finite_of_numberField (fun a : Exts f g => a.val)
    Subtype.val_injective (fun a => a.prop)
  exact (Nat.card_eq_fintype_card (α := Exts f g)).symm.trans
    (hg.card_emb f e.1 e.prop g.finite_of_numberField)

end

variable [GlobalFormation]

abbrev P : Formation site where
  A K := IdeleClass K
  map f := (IdeleClass.map f).toMonoidHom
  id _ := MonoidHom.ext IdeleClass.map_id
  comp f g := MonoidHom.ext (IdeleClass.map_comp g f)
  emb _ := emb_map _
  norm f := (IdeleClass.norm f).toMonoidHom
  norm_proper _ := norm_proper _
  norm_product _ _ := norm_product
  ρ f := classAct f.base
  act _ _ _ := classAct_apply ..
  descent f a h := by
    exact IdeleClass.descent f.gal a fun g => (classAct_apply _ _ _).symm.trans (h g)
  van f := GlobalFormation.vanH1 f.gal
  inv f := globalInv f.base
  isInv f := GlobalFormation.laws.isInvariant f.gal
  inv_res f g i j sq _ _ _ x := GlobalFormation.laws.res f.gal g.gal i j sq x

end OAI.NumberTheory.Langlands.GlobalAssembly
