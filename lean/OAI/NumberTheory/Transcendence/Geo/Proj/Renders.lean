module

public import OAI.NumberTheory.Transcendence.Geo.Proj.General
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Perturb
import OAI.NumberTheory.Transcendence.Geo.Proj.Jet

/-!
# Quadratic perturbations from projective coordinates

If a tuple of functions contains all quadratic monomials in projective
embedding coordinates (up to a common unit), they separate points and
second-order jets as needed for the Morse perturbation theorem.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {ι κ R R' : Type} [Fintype ι] [Fintype κ] [CommRing R] [CommRing R']

namespace Scheme.Hom

variable {X : Scheme.{0}} (f : X ⟶ Sp R)
    (c : ι → R) (h : ι → X.Raw)

lemma rawMap_linCombo {X' : Scheme.{0}} (a : X' ⟶ X) (f' : X' ⟶ Sp R') (σ : R →+* R')
    (w : a ≫ f = f' ≫ Sp.map σ) :
    a.rawMap (f.linCombo c h) = f'.linCombo (σ ∘ c) (fun i ↦ a.rawMap (h i)) := by
  unfold linCombo
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, spCoord_def, ← RingHom.comp_apply, ← comp_rawMap, w,
    comp_rawMap, RingHom.comp_apply, Sp.rawMap_map, ← spCoord_def]
  rfl

lemma rawMap_linCombo' {X' : Scheme.{0}} (a : X' ⟶ X) (f' : X' ⟶ Sp R)
    (w : a ≫ f = f') :
    a.rawMap (f.linCombo c h) = f'.linCombo c (fun i ↦ a.rawMap (h i)) :=
  rawMap_linCombo _ _ _ _ _ (.id R) (by rw [Sp.map_id, Category.comp_id, w])

lemma linCombo_mul (u : X.Raw) :
    f.linCombo c (fun i ↦ h i * u) = f.linCombo c h * u := by
  simp only [linCombo, Finset.sum_mul, mul_assoc]

lemma linCombo_of_subfamily (h' : κ → X.Raw) (w : ∀ i, ∃ j, h' j = h i) :
    ∃ c', f.linCombo c h = f.linCombo c' h' := by
  classical
  choose a ha using w
  refine ⟨fun j ↦ ∑ i, if a i = j then c i else 0, ?_⟩
  simp only [linCombo, map_sum, Finset.sum_mul, apply_ite f.spCoord, map_zero,
    ite_mul, zero_mul]
  conv => rhs; rw [Finset.sum_comm]
  simp [ha]

lemma eval_linCombo_congr {A : Type} [CommRing A] [IsLocalRing A] (x y : X.pt A)
    (e : f.pt x = f.pt y) (w : ∀ i, x.eval (h i) = y.eval (h i)) :
    x.eval (f.linCombo c h) = y.eval (f.linCombo c h) := by
  simp only [linCombo, map_sum, map_mul, eval_spCoord, w, e]

end Scheme.Hom

namespace SFT

variable {k : Type} [Field k] {X : SchFT k}

lemma Renders.of_subfamily {h : ι → X.X.Raw} {h' : κ → X.X.Raw}
    (hr : X.Renders h) (w : ∀ i, ∃ j, h' j = h i) : X.Renders h' where
  sep x y e := hr.sep x y fun i ↦ by obtain ⟨j,hj⟩ := w i; rw [← hj]; exact e j
  jet x a := by
    obtain ⟨c,hc⟩ := hr.jet x a
    obtain ⟨c',hc'⟩ := X.π.linCombo_of_subfamily c h h' w
    exact ⟨c',hc' ▸ hc⟩

open IsLocalRing

private lemma jets {g : X.X ⟶ PSpace ι} [Mono (prod.lift X.π g)]
    {s : ι → X.X.Raw} (h : PSpace.HasCoords g s)
    {u : X.X.Raw} (hu : ∀ x, IsUnit (u x))
    (x : κ → X.ratPt) (hinj : Function.Injective x)
    (m : κ → ℕ) (hm : ∑ i, m i ≤ 3)
    (v : ∀ i, X.X.Os (x i).val.support) :
    ∃ c, ∀ i, v i -
      X.π.linCombo c (fun j : Fin 2 → ι ↦ (∏ a, s (j a)) * u) (x i).val.support ∈
      maximalIdeal _ ^ m i := by
  choose w hw using fun i ↦ (hu (x i).val.support).dvd (a := v i)
  obtain ⟨c,hc⟩ := h.jets_sum X.π (x := fun i ↦ (x i).val)
    (fun i ↦ (x i).property) (Subtype.val_injective.comp hinj) (n := 2) hm w
  refine ⟨c, fun i ↦ ?_⟩
  rw [X.π.linCombo_mul c (fun j ↦ ∏ a, s (j a)), Pi.mul_apply, hw,
    mul_comm _ (w i), ← sub_mul]
  exact Ideal.mul_mem_right _ _ (hc i)

lemma renders_quadratic {g : X.X ⟶ PSpace ι} [Mono (prod.lift X.π g)]
    {s : ι → X.X.Raw} (h : PSpace.HasCoords g s)
    (u : X.X.Raw) (hu : ∀ x, IsUnit (u x)) :
    X.Renders (fun j : Fin 2 → ι ↦ (∏ a, s (j a)) * u) where
  jet x a := by
    obtain ⟨c,hc⟩ := jets h hu (fun _ : Unit ↦ x)
      (Function.injective_of_subsingleton _) (fun _ ↦ 3) (by simp) (fun _ ↦ a)
    exact ⟨c,hc ()⟩
  sep x y e := by
    by_contra hxy
    let z : Bool → X.ratPt := fun b ↦ if b then x else y
    have hz : Function.Injective z := by
      rintro (_ | _) (_ | _) h'
      · rfl
      · exact (hxy h'.symm).elim
      · exact (hxy h').elim
      · rfl
    let v (i : Bool) : X.X.Os (z i).val.support := if i then 1 else 0
    obtain ⟨c,hc⟩ := jets h hu z hz (fun _ ↦ 1) (by simp) v
    simp_rw [pow_one, ← Scheme.pt.ker_evalOs_eq_maximalIdeal, RingHom.mem_ker,
      map_sub, ← Scheme.pt.eval_def, sub_eq_zero] at hc
    have := X.π.eval_linCombo_congr c _ (z true).val (z false).val
      ((z true).property.trans (z false).property.symm) e
    rw [← hc, ← hc] at this
    simp [v] at this

open Filter

lemma Perturbation.generally_simple_morse [IsAlgClosed k] [Smooth X.π]
    (P : Perturbation ι X) (hr : X.Renders P.h) (h2 : (2 : k) ≠ 0) :
    ∀ᶠ c in generalCoefficients ι k, X.SimpleMorse (P.fiber c) := by
  obtain ⟨U,hd,hU⟩ := P.simple_morse hr h2
  let x : Sp (MvPolynomial ι k) := genericPoint _
  have : Nonempty (Params ι k).X := ⟨x⟩
  obtain ⟨y,hy⟩ := hd.nonempty
  filter_upwards [(tendsto_eval_support y).eventually (U.isOpen.mem_nhds hy)] with c hc
  rw [← Params.coord_mkPt (Sp.pt (.id k)) c]
  apply hU
  rw [← Sp.pt_toRingHom (Params.mkPt _ c).val, Params.toRingHom,
    Sp.toRingHom_pt, Params.coord_mkPt]
  exact hc

lemma Renders.generally_simple_morse [IsAlgClosed k] [Smooth X.π]
    {h : ι → X.X.Raw} (hr : X.Renders h)
    (reg : ∀ i, X.X.RegOn Set.univ (h i)) (h2 : (2 : k) ≠ 0) :
    ∀ᶠ c in generalCoefficients ι k, X.SimpleMorse (X.π.linCombo c h) := by
  let P : Perturbation ι X := ⟨0,h,X.X.regOn_zero _,reg⟩
  simpa [P,Perturbation.fiber] using P.generally_simple_morse hr h2

end SFT

end AlgebraicGeometry
