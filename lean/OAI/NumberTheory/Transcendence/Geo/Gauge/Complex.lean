module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Sys
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite

/-! # Gauge actions with complex coefficients -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Matrix Module
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence

variable {K : Type} [Field K] (s : K →+* ℂ)
variable {X Y : Cell (SchFT K)}
variable {i j k t : ℤ}

namespace Cell

section
variable {S : Scheme.{0}} {X Y : Cell (SFT S)} (s : S.pt ℂ)
  (R A : Type) [CommRing R] [CommRing A] [Algebra R A]

lemma castB_crossB (h : i+j=k) (x : X.HB s R i) (y : Y.HB s R j) :
    (X ⊗ Y).castB s k R A (crossB s R h x y) =
      crossB s A h (X.castB s i R A x) (Y.castB s j R A y) :=
  postS_crossS (SFT.anFunctor s) R (algebraMap R A) h x y

end

variable [HBFinite]

/-- Complexified Betti is Betti with complex coefficients. -/
def toBC (X : Cell (SchFT K)) (s : K →+* ℂ) (i : ℤ) :
    X.HC s i ≃ₗ[ℂ] X.HB (Sp.pt s) ℂ i :=
  (X.isBaseChange_castB (Sp.pt s) i ℚ ℂ).equiv

lemma toBC_tmul (r : ℂ) (x) :
    X.toBC s i (r ⊗ₜ[ℚ] x) = r • X.castB (Sp.pt s) i ℚ ℂ x :=
  IsBaseChange.equiv_tmul ..

lemma toBC_pullC (f : X ⟶ Y) (x) :
    X.toBC s i (pullC s i f x) =
      pullB (Sp.pt s) ℂ i f (Y.toBC s i x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul r x =>
    unfold pullC
    rw [LinearMap.baseChange_tmul, toBC_tmul, toBC_tmul, map_smul]
    rw [castB_apply]
    unfold pullB
    rw [postS_pullS, castB_apply]

lemma toBC_shiftC (h : t+j=i) (x) :
    X.toBC s j (X.shiftC s h x) =
      X.shiftB (Sp.pt s) ℂ h ((X.shift t).toBC s i x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul r x =>
    change X.toBC s j (r ⊗ₜ[ℚ] X.shiftB (Sp.pt s) ℚ h x) = _
    rw [toBC_tmul, toBC_tmul, map_smul, castB_apply, castB_apply]
    unfold shiftB
    rw [shiftS_postS]


lemma toBC_crossC (h : i+j=k) (x : X.HC s i) (y : Y.HC s j) :
    (X ⊗ Y).toBC s k (crossC s h x y) =
      crossB (Sp.pt s) ℂ h (X.toBC s i x) (Y.toBC s j y) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | tmul t y =>
      unfold crossC
      rw [LinearMap.baseChange₂_tmul, toBC_tmul, toBC_tmul, toBC_tmul,
        castB_crossB, map_smul _ r, LinearMap.smul_apply, map_smul, smul_smul]

lemma toBC_oneC :
    (𝟙_ (Cell (SchFT K))).toBC s 0 (oneC s) =
      unitB (Sp.pt s) ℂ 1 := by
  rw [oneC, toBC_tmul, one_smul, castB_apply, unitB_oneS, unitB_oneS]
  unfold oneS
  apply (singleS (SFT.anFunctor (Sp.pt s)) ℂ 0 (𝟙_ _)).injective
  rw [LinearEquiv.apply_symm_apply]
  erw [singleS_postS, LinearEquiv.apply_symm_apply, Betti.post_constClass]
  exact congrArg _ (map_one (algebraMap ℚ ℂ))


end Cell
open Cell
variable [HBFinite] {s}

namespace BaseGauge

variable (g : BaseGauge s)

/-- Transport of gauge action to Betti with complex coefficients. -/
def actB (X : Cell (SchFT K)) (i : ℤ) :
    Module.End ℂ (X.HB (Sp.pt s) ℂ i) :=
  (X.toBC s i).conj (g.act X i)

lemma actB_toBC (x) : g.actB X i (X.toBC s i x) = X.toBC s i (g.act X i x) := by
  simp [actB, LinearEquiv.conj_apply]

lemma actB_pull (f : X ⟶ Y) (x) :
    g.actB X i (pullB (Sp.pt s) ℂ i f x) =
      pullB (Sp.pt s) ℂ i f (g.actB Y i x) := by
  obtain ⟨x,rfl⟩ := (Y.toBC s i).surjective x
  rw [actB_toBC, ← toBC_pullC, actB_toBC, g.pull, toBC_pullC]

lemma actB_shift (h : t+j=i) (x) :
    g.actB X j (X.shiftB (Sp.pt s) ℂ h x) =
      X.shiftB (Sp.pt s) ℂ h (g.actB (X.shift t) i x) := by
  obtain ⟨x,rfl⟩ := ((X.shift t).toBC s i).surjective x
  rw [actB_toBC, ← toBC_shiftC, actB_toBC, g.shift, toBC_shiftC]


lemma actB_cross (h : i+j=k) (x) (y) :
    g.actB (X ⊗ Y) k (crossB (Sp.pt s) ℂ h x y) =
      crossB (Sp.pt s) ℂ h (g.actB X i x) (g.actB Y j y) := by
  obtain ⟨x,rfl⟩ := (X.toBC s i).surjective x
  obtain ⟨y,rfl⟩ := (Y.toBC s j).surjective y
  rw [actB_toBC, actB_toBC, ← toBC_crossC, actB_toBC, g.cross, toBC_crossC]

lemma actB_unit :
    g.actB (𝟙_ _) 0 = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x,rfl⟩ := (Cell.toBC _ s 0).surjective x
  rw [actB_toBC, act_unit]; rfl

lemma actB_Gm (x) : g.actB (single (Gm K)) 1 x = g.chi • x := by
  obtain ⟨x,rfl⟩ := (Cell.toBC _ s 1).surjective x
  rw [actB_toBC, act_Gm, map_smul]

lemma actB_bijective_iff :
    Function.Bijective (g.actB X i) ↔ Function.Bijective (g.act X i) := by
  rw [← Function.Bijective.of_comp_iff _ (X.toBC s i).bijective,
    ← (X.toBC s i).bijective.of_comp_iff' (g.act X i)]
  exact iff_of_eq (congrArg Function.Bijective (funext (fun x => g.actB_toBC x)))


lemma matrix_actB {n : Type} [DecidableEq n] [Fintype n] (b : X.BBasis s i n) :
    LinearMap.toMatrix (X.castBasis (Sp.pt s) i ℚ ℂ b)
      (X.castBasis (Sp.pt s) i ℚ ℂ b) (g.actB X i) = g.matrix X i b := by
  let c := (b.baseChange ℂ).map (X.toBC s i)
  change LinearMap.toMatrix c c _ = _
  ext j k
  rw [matrix, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  unfold c
  rw [Basis.map_apply, actB_toBC, Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

@[simp] lemma one_actB : (1 : BaseGauge s).actB X i = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x,rfl⟩ := (X.toBC s i).surjective x
  rw [actB_toBC]
  rfl

@[simp] lemma mul_actB (h : BaseGauge s) :
    (g*h).actB X i = g.actB X i ∘ₗ h.actB X i := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x,rfl⟩ := (X.toBC s i).surjective x
  rw [LinearMap.comp_apply, actB_toBC, actB_toBC, actB_toBC]
  rfl

end BaseGauge

lemma Gauge.bijective_actB (g : Gauge s) (X : Cell (SchFT K)) (i : ℤ) :
    Function.Bijective (g.actB X i) :=
  g.actB_bijective_iff.mpr (g.bijective ..)


lemma BaseGauge.actB_shift_symm (g : BaseGauge s) (h : t+j=i) (x) :
    g.actB (X.shift t) i ((X.shiftB (Sp.pt s) ℂ h).symm x) =
      (X.shiftB (Sp.pt s) ℂ h).symm (g.actB X j x) := by
  apply (X.shiftB (Sp.pt s) ℂ h).injective
  rw [← g.actB_shift, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

lemma BaseGauge.actB_δ (g : BaseGauge s) (f : X ⟶ Y) (h : i+1=j) (x) :
    g.actB _ j (δB (Sp.pt s) ℂ f h x) = δB (Sp.pt s) ℂ f h (g.actB X i x) := by
  unfold δB
  rw [δS_eq, δS_eq, map_neg]
  rw [g.actB_pull, g.actB_shift_symm]

end OAI.NumberTheory.Transcendence
