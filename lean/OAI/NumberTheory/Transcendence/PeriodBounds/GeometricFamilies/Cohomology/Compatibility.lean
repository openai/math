module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Periods
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.HodgeCoordinates
import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightOps
import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeOps

/-!
# Compatibility on cohomology fibers

Maps along changes of base and connecting morphisms, on every fiber.
Uses and adapts this project throughout (Tags, Deligne, ...).
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open AlgebraicGeometry CategoryTheory Cell Geo Matrix Groups Module

variable {A B : Type} [CommRing A] [CommRing B]
  {X Z : Cell (SchFT A)} {Y : Cell (SchFT B)}
  {n : Type} [Fintype n] [DecidableEq n]
  {i j : ℤ}

section

variable [Tagging]

lemma mhs_existsUnique {pt : (Sp A).pt ℂ}
    (b : Basis n ℚ (X.HB pt ℚ i)) : ∃! M, FitsMHS pt b M := by
  simp_rw [Tagging.fits_iff]
  exact existsUnique_of_exists_of_unique (Tagging.tags b) (fun _ _ a b => a.uniq b)

variable [Comparison]

lemma keeps_along (i : ℤ) (s : A →+* ℂ) (t : B →+* ℂ)
    {σ : A →+* B} (u : Along Y X (Sp.map σ))
    (e : (Sp.map σ).pt (Sp.pt t) = Sp.pt s) :
    Keeps s t (u.pullB ℚ i e) (u.pullN i) where
  mhs h h' := (Tagging.fits_iff.mp h).along (Tagging.fits_iff.mp h')
  period h h' a d := h.square h' a d (u.pullB ℂ i e)
    (u.postS_pullB i e (algebraMap ℚ ℂ).toAddMonoidHom)
    (period_along u e)

lemma keeps_pull (i : ℤ) (s : A →+* ℂ) (u : Z ⟶ X) :
    Keeps s s (pullB _ ℚ i u) (pullN i u) := by
  have h := keeps_along i s s ((Along.vert u).cast Sp.map_id.symm)
    (hol_pt_comp (RingHom.comp_id s))
  rwa [Along.pullN_vert, Along.pullB_cast _ _ (Scheme.pt.pt_id _), Along.pullB_vert] at h

end

lemma delta_cast (pt : (Sp A).pt ℂ) (u : X ⟶ Z) (h : i+1 = j) (x) :
    (cone u).castB pt j ℚ ℂ (δB pt ℚ u h x) =
      δB pt ℂ u h (X.castB pt i ℚ ℂ x) :=
  (δS_postS _ _ u (algebraMap ℚ ℂ).toAddMonoidHom h x).symm

variable {m : Type} [Fintype m]

omit [DecidableEq n] in
-- As readout_pull
lemma betti_delta {pt : (Sp A).pt ℂ} {u : X ⟶ Z} {h : i+1 = j}
    {b : Basis n ℚ (X.HB pt ℚ i)}
    {c : Basis m ℚ ((cone u).HB pt ℚ j)}
    {β : Matrix m n ℚ}
    (a : Expresses β (δB pt ℚ u h ∘ b) c) (v : n → ℂ) :
    betti c (β.map (algebraMap ℚ ℂ) *ᵥ v) = δB pt ℂ u h (betti b v) := by
  have p := (a.mapₛₗ ((cone u).coeffB pt j (algebraMap ℚ ℂ))).congr_left
    (fun k => delta_cast pt u h (b k))
  simp only [betti, Fintype.linearCombination_apply, map_sum, map_smul]
  exact (p.mulVec v).symm

lemma keeps_delta [Comparison] (s : A →+* ℂ) (u : X ⟶ Z) (h : i+1 = j) :
    Keeps s s (δB _ ℚ u h) (coneδ (N A) u h) where
  period g g' a d := g.square g' a d (δB _ ℂ u h) (delta_cast _ u h) (period_delta u s h)
  mhs g g' a := by
    have e := hol_pt_comp (RingHom.id_comp s)
    have c := Along.comm_bc (Sp.map s) u
    obtain ⟨w,f⟩ := g _ _ e (X.isCart_bc _)
    obtain ⟨w',f'⟩ := g' _ _ e ((X.isCart_bc _).cone (Z.isCart_bc _) c)
    constructor
    · intro _ g; exact Matrix.ext fun _ _ => g _
    · intro k
      rw [w, w']
      rintro _ ⟨v,hv,rfl⟩
      rw [Submodule.mem_comap, LinearMap.comp_apply, mulVecLin_apply, betti_delta a,
        ← Along.δB_pullB]
      exact δB_mem_W _ _ hv
    · intro k
      rw [f, f']
      rintro _ ⟨v,hv,rfl⟩
      rw [Submodule.mem_comap, LinearMap.comp_apply, mulVecLin_apply, betti_delta a,
        ← Along.δB_pullB]
      exact δB_mem_F _ _ hv

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
