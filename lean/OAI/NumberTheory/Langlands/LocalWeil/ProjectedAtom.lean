module

public import OAI.NumberTheory.Langlands.LocalWeil.LocalAtom
public import OAI.NumberTheory.Langlands.FinPlace.ContactBasic
public import OAI.NumberTheory.Langlands.LocalClosureEmbeddings
public import OAI.NumberTheory.Langlands.FinPlace.InertiaNum
import OAI.NumberTheory.Langlands.PlacesContactSum
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Global Galois projection of local contact intensity
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace LocalWeil

open MeasureTheory.Langlands

open _root_.MeasureTheory Set UpperRam WeilDegree Function
open scoped ENNReal Place.CompAlgebra

variable {F : Type} [Field F] [NumberField F] (v : FinPlace ℚ) (w : FinPlace F)
  (i : F →+* AlgClosure v.Comp)
  (hi : ∀ x : F, ‖i x‖ = w.toPlace.abv x)
  (r : AbsGal v.Comp →ₜ* Gal(F/ℚ))
  (hr : ∀ (g : AbsGal v.Comp) (x : F), i (r g x) = g (i x))
include hi hr

private lemma inside (g : AbsGal v.Comp) : r g ∈ w.decomp ℚ := by
  rw [w.toPlace.mem_decomp_iff]
  refine Place.ext fun x => ?_
  rw [Place.abv_restrict]
  change w.toPlace.abv (r g x) = _
  rw [← hi,← hi,hr]
  exact (isometry_of_isAlgebraic g.toAlgHom).norm_map_of_map_zero (map_zero _) _

omit hr in
private lemma extension [Fact (w.restrict (algebraMap ℚ F) = v)] :
    ∃ f : w.Comp →ₐ[v.Comp] AlgClosure v.Comp, Continuous f ∧
      ∀ x, f (algebraMap F _ x) = i x := by
  obtain ⟨f,hf,h⟩ := w.toPlace.exists_extend_bar i hi
  have hc : ∀ x, f (algebraMap v.Comp _ x) = algebraMap _ _ x := by
    let a := algebraMap v.Comp w.Comp
    let b := algebraMap v.Comp (AlgClosure v.Comp)
    exact v.toPlace.comp_ext (f := f.comp a) (g := b)
      (hf.continuous.comp (isometry_algebraMap _ _).continuous)
      (isometry_algebraMap _ _).continuous
      (RingHom.congr_fun (Subsingleton.elim
        ((f.comp a).comp (algebraMap ℚ _)) (b.comp (algebraMap ℚ _))))
  exact ⟨⟨f,hc⟩,hf.continuous,h⟩

variable [IsGalois ℚ F]

private lemma in_group [Fact (w.restrict (algebraMap ℚ F) = v)]
    {s : w.decomp ℚ} (hs : s ≠ 1) :
    (subHaar (inertia _) + wildMeasure _ : Measure (LocalWeil v.Comp))
        (r.comp (toGalois v.Comp) ⁻¹' {s.val}) =
      ENNReal.ofReal (w.inertiaNum s.val) := by
  obtain ⟨f,hf,he⟩ := extension v w i hi
  let r' : AbsGal v.Comp →ₜ* w.decomp ℚ :=
    ⟨r.toMonoidHom.codRestrict _ (inside v w i hi r hr),
      (map_continuous r).subtype_mk _⟩
  let j : w.decomp ℚ →ₜ* Gal(w.Comp/v.Comp) :=
    ⟨Place.decompLift v.toPlace w.toPlace,continuous_of_discreteTopology⟩
  have hj : Injective j := Place.decompLift_injective _ _
  have hjs : j s ≠ 1 := mt (map_eq_one_iff _ hj).mp hs
  have htt (g : AbsGal v.Comp) : ∀ x, f (j (r' g) x) = g (f x) := by
    refine w.toPlace.comp_ext (hf.comp (Ram.isometry (j (r' g))).continuous)
      ((isometry_of_isAlgebraic g.toAlgHom).continuous.comp hf) ?_
    intro x
    change f (Place.decompLift _ _ _ _) = g (f _)
    rw [Place.decompLift_algebraMap,he,he]
    exact hr g x
  have hd : w.inertiaNum s.val = Ram.contactR (j s) := by
    simpa only [FinPlace.absRamIdx_rat,Nat.cast_one,div_one] using! w.inertiaNum_decompLift v s
  rw [hd,← local_atom f (j.comp r') htt hjs]
  congr 1
  ext x
  change (r' (toGalois _ x)).val = s.val ↔ j (r' (toGalois _ x)) = j s
  rw [hj.eq_iff, ← Subtype.ext_iff]

theorem projected_atom (hv : w.restrict (algebraMap ℚ F) = v)
    {s : Gal(F/ℚ)} (hs : s ≠ 1) :
    (subHaar (inertia _) + wildMeasure _ : Measure (LocalWeil v.Comp))
        (r.comp (toGalois v.Comp) ⁻¹' {s}) =
      ENNReal.ofReal (w.inertiaNum s) := by
  by_cases h : s ∈ w.decomp ℚ
  · have := Fact.mk hv
    exact in_group v w i hi r hr (s := ⟨s,h⟩) (fun e => hs (congrArg Subtype.val e))
  · have hempty : r.comp (toGalois v.Comp) ⁻¹' {s} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x (hx : r (toGalois _ x) = s) =>
        h (hx ▸ inside v w i hi r hr _)
    rw [hempty, measure_empty,w.inertiaNum_eq_zero (fun ha => h (w.inertia_le_decomp ℚ ha)),
      ENNReal.ofReal_zero]

end OAI.NumberTheory.Langlands.LocalWeil
