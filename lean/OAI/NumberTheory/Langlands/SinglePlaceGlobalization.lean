module

public import OAI.NumberTheory.Langlands.Place.Map
public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.NumberTheory.Langlands.RingHom.Explicit

import OAI.NumberTheory.Langlands.ClosureHom.Coset
import OAI.NumberTheory.Langlands.PlacesGalois
import OAI.NumberTheory.Langlands.Deform.DeformGroup
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous

/-! # Globalizing an extension at one place -/

namespace OAI.NumberTheory.Langlands

open Langlands

variable {A : Type} [NontriviallyNormedField A] [LocalFld A]
variable {K : Type} [Field K] [NumberField K]

open Langlands.ClosureHom

private lemma same {B B' : Type}
    [NontriviallyNormedField B] [LocalFld B]
    [NontriviallyNormedField B'] [LocalFld B']
    (f : ClosureHom A B) (g : ClosureHom A B')
    (hf : Continuous f.base) (hg : Continuous g.base)
    (eq : f.range = g.range) :
    ∃ e : B ≃+* B', Isometry e ∧ ∀ a, e (f.base a) = g.base a := by
  have ff := f.base.finite_of_continuous_local hf
  have fg := g.base.finite_of_continuous_local hg
  obtain ⟨h, hh⟩ := f.exists_factor ff g eq.ge
  obtain ⟨k, hk⟩ := g.exists_factor fg f eq.le
  have right : h.comp k = .id _ :=
    g.comp_right_cancel fg ((congrArg (h.comp ·) hk).trans hh)
  have hb : Function.Bijective h.base :=
    ⟨h.base.injective, fun x => ⟨k.base x, congrArg (fun t => t.base x) right⟩⟩
  refine ⟨RingEquiv.ofBijective _ hb, ?_, fun a => congrArg (fun t => t.base a) hh⟩
  change Isometry h.base
  refine AddMonoidHomClass.isometry_of_norm _ (fun x => ?_)
  rw [← norm_algebraMap'' (L := AlgClosure B'), ← h.commutes,
    ← f.bar_emb ff x, ← RingHom.comp_apply, ← comp_bar, hh,
    (g.isometry_bar hg).norm_map_of_map_zero (map_zero _),
    ← (f.isometry_bar hf).norm_map_of_map_zero (map_zero _),
    f.bar_emb, norm_algebraMap'']

private lemma full {G H : Type} [Group G] [Group H]
    (g : G →* H) (U : Subgroup G) (V : Subgroup H) [Finite (G ⧸ U)] [Finite (H ⧸ V)]
    (hi : V.index = U.index) (hf : ∀ x, g x ∈ V ↔ x ∈ U) (r : H) :
    ∃ t, (g t)⁻¹ * r ∈ V := by
  have e (x y : G) : (x : G ⧸ U) = y ↔ (g x : H ⧸ V) = g y := by
    rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul, hf]
  let m : G ⧸ U → H ⧸ V := Quotient.lift (fun x => ↑(g x))
    (fun x y h => (e x y).mp (Quotient.sound h))
  have inj : Function.Injective m := by
    intro x y
    induction x,y using Quotient.inductionOn₂ with
    | _ x y => exact (e x y).mpr
  let := Fintype.ofFinite (G ⧸ U)
  let := Fintype.ofFinite (H ⧸ V)
  have bij := (Fintype.bijective_iff_injective_and_card m).2
    ⟨inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hi.symm⟩
  obtain ⟨t,ht⟩ := bij.2 r
  obtain ⟨x,rfl⟩ := Quotient.exists_rep t
  exact ⟨x, QuotientGroup.eq.mp ht⟩

public lemma Place.globalize (v : Place K) (b : v.Comp →+* A) (hb : Continuous b) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : K →+* L) (w : Place L)
      (e : w.Comp ≃+* A),
      j.degree = b.degree ∧ (∀ w', w'.restrict j = v ↔ w' = w) ∧
      Isometry e ∧ ∀ x, e (algebraMap L _ (j x)) = b (algebraMap K _ x) := by
  let g := v.loc
  let B := ClosureHom.of b
  have bf : B.base.Finite := b.finite_of_continuous_local hb
  let U := B.openRange bf
  obtain ⟨V, hi, hv⟩ := Deform.one g v.denseRange U
  obtain ⟨L, _, f, ff, hV⟩ := ClosureHom.exists_range V
  have : NumberField L :=
    letI := f.base.toAlgebra
    haveI : Module.Finite K L := ff
    NumberField.of_module_finite K L
  -- Use identity double coset. Extend associated embedding of L.
  obtain ⟨w,i,hii,hiL⟩ := Langlands.exists_extend_bar (f.locEmb g 1)
  have e : f.locPlace g 1 = w := Place.ext fun x => by
    rw [abv_locPlace, ← hiL, hii.norm_map_of_map_zero (map_zero _), w.norm_algebraMap]
  have gv : Place.ofLocal g.base = v := v.ofLocal_comp
  have hw : w.restrict f.base = v := by rw [← e, restrict_locPlace, gv]
  have hc (x) : i (Place.map f.base hw x) = algebraMap v.Comp _ x := by
    refine v.comp_ext (hii.continuous.comp (Place.continuous_map ..))
      (isometry_algebraMap _ _).continuous ?_ x
    intro y
    rw [Function.comp_apply, Place.map_algebraMap, hiL, locEmb_base]
    rfl
  let c := ClosureHom.ofEmb (Place.map f.base hw) i hc
  have cc : Continuous c.base := Place.continuous_map ..
  have eq : c.range = B.range := by
    ext σ
    change _ ↔ σ ∈ U
    rw [c.mem_range_iff (c.base.finite_of_continuous_local cc), ofEmb_emb, ← hv]
    change _ ↔ g.galMap σ ∈ V.toSubgroup
    rw [← hV, f.mem_range_iff ff]
    have h (x) : σ (i (algebraMap L _ x)) = i (algebraMap L _ x) ↔
        g.galMap σ (f.emb ff x) = f.emb ff x := by
      rw [hiL, locEmb_apply]
      simp only [AlgEquiv.one_apply, ← bar_galMap, g.bar.injective.eq_iff]
    exact ⟨fun hy x => (h x).mp (hy _), fun hy => w.comp_ext
      ((continuous_const_smul σ).comp hii.continuous) hii.continuous
      (fun x => (h x).mpr (hy x))⟩
  obtain ⟨E,hE,hb'⟩ := same c B cc hb eq
  refine ⟨L, _, inferInstance, f.base, w, E, ?_, ?_, hE, fun x => ?_⟩
  · rw [← f.index_range ff, hV, hi]
    exact B.index_range bf
  · intro w'
    refine ⟨fun hw' => ?_, fun h => h.symm ▸ hw⟩
    obtain ⟨r,rfl⟩ := f.exists_locPlace g v.denseRange w' (hw'.trans gv.symm)
    obtain ⟨t,ht⟩ := full g.galMap.toMonoidHom _ _ hi hv r
    change (g.galMap t)⁻¹ * r ∈ _ at ht
    rw [← hV, ← map_inv] at ht
    obtain ⟨σ,hσ⟩ := ht
    exact (f.locPlace_congr g (hσ.symm.trans (one_mul _).symm)).trans e
  · rw [← Place.map_algebraMap _ hw]
    exact hb' _

public lemma FinPlace.globalize (v : FinPlace K) (b : v.Comp →+* A) (hb : Continuous b) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : K →+* L) (w : FinPlace L)
      (e : w.Comp ≃+* A),
      j.degree = b.degree ∧ (∀ w', w'.restrict j = v ↔ w' = w) ∧
      Isometry e ∧ ∀ x, e (algebraMap L _ (j x)) = b (algebraMap K _ x) := by
  obtain ⟨L, _, _, j, (w|w), e, hd, hu, he, hc⟩ := v.toPlace.globalize b hb
  · refine ⟨L, _, inferInstance, j, w, e, hd, fun w' => ?_, he, hc⟩
    exact Place.finite.injEq .. |>.to_iff.symm.trans
      ((hu w'.toPlace).trans (Place.finite.injEq ..).to_iff)
  · cases (hu _).mpr rfl

public lemma exists_global_fin (A : Type) [NontriviallyNormedField A] [LocalFld A]
    [IsUltrametricDist A] :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (v : FinPlace K)
      (e : v.Comp ≃+* A), Isometry e := by
  obtain ⟨v,h,-⟩ := Place.ofLocal_finite (algebraMap ℚ A)
  let t := v.toPlace.extend (algebraMap ℚ A) (fun x => by rw [h, Place.abv_ofLocal])
  obtain ⟨K, _, _, _, w, e, _, _, he, -⟩ := v.globalize t (Place.isometry_extend _ _ _).continuous
  exact ⟨K,_,inferInstance,w,e,he⟩

end OAI.NumberTheory.Langlands
