module

public import OAI.NumberTheory.Langlands.GlobalLocalization
public import OAI.RepresentationTheory.Langlands.MackeyCondition.Mackey
public import OAI.NumberTheory.Langlands.Place.Map

import OAI.NumberTheory.Langlands.PlacesMackey
import OAI.NumberTheory.Langlands.MotionArc.ArcProperties
import OAI.NumberTheory.Langlands.LocalWeil.Dense

/-!
# Mackey for global Weil localizations
-/

public section
open Topology

namespace OAI.NumberTheory.Langlands.IsWeilLocalization

open RepresentationTheory.Langlands

open GW WeilLocalization

variable [WeilLocalization] {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E}
    {v : Place F} {f : ClosureHom F v.Comp} {l : LocalWeil v.Comp →ₜ* GW ι}

/-- The local-global square for Weil groups commutes up to conjugation by the
appropriate representative. -/
theorem square_rep (hl : IsWeilLocalization ι v f l)
    (a : MotionArc GlobalWeilCompact ι ι')
    {w : Place E} {f' : ClosureHom E w.Comp} {l' : LocalWeil w.Comp →ₜ* GW ι'}
    (hl' : IsWeilLocalization ι' w f' l')
    (g : ClosureHom v.Comp w.Comp) (hg : Continuous g.base)
    (h : g.base.comp (algebraMap F v.Comp) = (algebraMap E w.Comp).comp a.f.base) :
    ∃ z : GW ι,
      g.comp (f.comp (.auto (ZF.gal _ ι z))) = f'.comp a.f ∧
      ∀ x, l (LocalWeil.map g hg x) * z = z * a.map (l' x) := by
  obtain ⟨σ, e⟩ := ClosureHom.exists_auto (g.comp f) (f'.comp a.f)
    (by simpa [hl.base, hl'.base] using h)
  obtain ⟨z, rfl⟩ := ZF.gal_surjective GlobalWeilCompact ι σ
  rw [ClosureHom.comp_assoc] at e
  obtain ⟨m, hm, hm'⟩ := hl.exists_conj z
  obtain ⟨n, hn, en⟩ := hm.restrict a w f' hl'.base g hg e
  obtain ⟨y, hy, e'⟩ := conjugate hn hl'
  refine ⟨z * a.map y, ?_, fun x => ?_⟩
  · rw [map_mul, a.gal_map, hy, map_one, mul_one, e]
  · rw [hm', ← en, e', map_mul, map_mul, map_inv]
    group

/-- Mackey condition using arbitrary localizations and indexing of the places over v. -/
theorem mackey (hl : IsWeilLocalization ι v f l)
    (a : MotionArc GlobalWeilCompact ι ι')
    {I : Type*} (w : I → Place E)
    (hi : Function.Injective w)
    (hs : ∀ u : Place E, u.restrict a.f.base = v → u ∈ Set.range w)
    {f' : ∀ i, ClosureHom E (w i).Comp}
    {l' : ∀ i, LocalWeil (w i).Comp →ₜ* GW ι'}
    (hl' : ∀ i, IsWeilLocalization ι' (w i) (f' i) (l' i))
    (g : ∀ i, ClosureHom v.Comp (w i).Comp) (hg : ∀ i, Continuous (g i).base)
    (h : ∀ i, (g i).base.comp (algebraMap F v.Comp) =
      (algebraMap E (w i).Comp).comp a.f.base) :
    ∃ r : I → GW ι,
      MackeyCondition a.map.toMonoidHom l.toMonoidHom (fun i => (l' i).toMonoidHom)
        (fun i => (LocalWeil.map (g i) (hg i)).toMonoidHom) r := by
  let p := ZF.gal GlobalWeilCompact ι
  have hd : DenseRange f.base := by rw [hl.base]; exact v.denseRange
  choose r hr hc using fun i => hl.square_rep a (hl' i) _ (hg i) (h i)
  have he (i) : a.f.IsLocRep f (f' i) (g i) (p (r i)) :=
    fun x => congrArg (fun k => k.bar x) (hr i)
  have hw (i) : a.f.locPlace f (p (r i)) = w i := by
    rw [(he i).locPlace (hg i), (hl' i).base, Place.ofLocal_comp]
  have hp {t i j y} (h : l t * r i = r j * a.map y) :
      f.galMap (LocalWeil.toGalois _ t) * p (r i) =
        p (r j) * a.f.galMap (ZF.gal _ ι' y) := by
    simpa only [p, map_mul, hl.gal, a.gal_map] using congrArg p h
  refine ⟨r, hc, fun z => ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hs (a.f.locPlace f (p z))
      (by rw [ClosureHom.restrict_locPlace, hl.base, Place.ofLocal_comp])
    obtain ⟨t, σ, ht⟩ := (a.f.locPlace_eq_iff f hd).mp ((hw i).trans hi)
    obtain ⟨x, hx⟩ := (LocalWeil.denseRange_toGalois v.Comp).exists_mem_open
      ((a.f.isOpen_range a.f.finite).preimage
        (show Continuous (fun t => (p z)⁻¹ * (f.galMap t * p (r i))) from
          continuous_const.mul (f.galMap.continuous.mul continuous_const)))
      ⟨t, σ, by dsimp; rw [ht, inv_mul_cancel_left]⟩
    have : z⁻¹ * (l x * r i) ∈ Set.range a.map := by
      rw [a.mem_range_map, map_mul, map_inv, map_mul, hl.gal]
      exact hx
    obtain ⟨y, hy⟩ := this
    exact ⟨i, x, y, (inv_mul_eq_iff_eq_mul.mp hy.symm)⟩
  · intro i j t y h
    exact hi ((hw i).symm.trans ((a.f.locPlace_congr f (hp h)).trans (hw j)))
  · intro i t y h
    obtain ⟨σ, hσ, -⟩ := (he i).stabilizer hd
      (by rw [(hl' i).base]; exact (w i).denseRange) (hg i) (hp h)
    obtain ⟨x, rfl, -⟩ := LocalWeil.map_pullback _ (hg i) _ _ hσ.symm
    exact ⟨x, rfl, a.map_injective (mul_left_cancel ((hc i x).symm.trans h))⟩

theorem _root_.OAI.NumberTheory.Langlands.GW.mackey
    (a : MotionArc GlobalWeilCompact ι ι') (v : Place F)
    {I : Type*} (w : I → Place E)
    (hi : Function.Injective w)
    (hs : ∀ u : Place E, u.restrict a.f.base = v → u ∈ Set.range w)
    (hw : ∀ i, (w i).restrict a.f.base = v)
    (g : ∀ i, ClosureHom v.Comp (w i).Comp) (hg : ∀ i, Continuous (g i).base)
    (h : ∀ i, (g i).base = Place.map a.f.base (hw i)) :
    ∃ r : I → GW ι,
      MackeyCondition a.map.toMonoidHom (placeLoc ι v).toMonoidHom
        (fun i => (placeLoc ι' (w i)).toMonoidHom)
        (fun i => (LocalWeil.map (g i) (hg i)).toMonoidHom) r :=
  (isWeilLocalization_placeLoc ι v).mackey a w hi hs (fun i => isWeilLocalization_placeLoc _ _)
    g hg (fun i => by
      rw [h]
      exact RingHom.ext fun x => Place.map_algebraMap ..)

end OAI.NumberTheory.Langlands.IsWeilLocalization
