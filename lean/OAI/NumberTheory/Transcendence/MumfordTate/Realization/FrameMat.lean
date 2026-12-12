module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Natural

/-!
# Betti matrix formulas

Pull, shift and cross matrices used for gauges and naturality are
defined rationally. Here they are identified as the matrices in
complex cohomology.

There is a parallel notation `Along.pullDMat`, in native de Rham
coefficients.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Module Matrix

namespace OAI.NumberTheory.Transcendence.Cell

variable {k l : Type} [Field k] [Field l] {u : k →+* l} {s : k →+* ℂ} {t : l →+* ℂ}
  {X : Cell (SchFT k)} {Y : Cell (SchFT l)} {i j d : ℤ}
  {m n : Type} [DecidableEq m] [Fintype m] [Fintype n]

namespace Along

abbrev pullDMat (f : Along Y X (Sp.map u)) (a : Basis m k (X.HD i)) (b : Basis n l (Y.HD i)) :=
  b.toMatrix (fun j => f.pullD i (a j))

lemma pullDMat_vert {Y : Cell (SchFT k)} (f : Y ⟶ X)
    (a : Basis m k (X.HD i)) (b : Basis n k (Y.HD i)) :
    ((vert f).cast Sp.map_id.symm).pullDMat a b =
      LinearMap.toMatrix a b (Cell.pullD i f) := by
  rw [pullDMat, pullD_vert, LinearMap.toMatrix_eq_basisToMatrix]; rfl

end Along

namespace Frames

lemma expresses_castB {M : Type*} [AddCommGroup M] [Module ℚ M]
    (r : X.Frames s i n)
    (a : Basis m ℚ M) (f : M →ₗ[ℚ] X.HB (Sp.pt s) ℚ i) :
    Expresses (LinearMap.toMatrixOver (algebraMap ℚ ℂ) a r.b f)
      (fun j => X.castB _ _ ℚ ℂ (f (a j))) r.bc := by
  constructor
  intro j
  simp_rw [LinearMap.toMatrixOver_apply]
  exact r.castB_repr _

lemma expresses_along (f : Along Y X (Sp.map u)) (h : t.comp u = s)
    (a : X.Frames s i m) (b : Y.Frames t i n) :
    Expresses (f.pullMat h a.b b.b)
      (fun j => f.pullB ℂ i (Geo.hol_pt_comp h) (a.bc j)) b.bc :=
  (b.expresses_castB ..).congr_left fun _ => f.postS_pullB ..

lemma expresses_pull {Y : Cell (SchFT k)} (f : Y ⟶ X)
    (a : X.Frames s i m) (b : Y.Frames s i n) :
    Expresses (pullMat s f a.b b.b)
      (fun j => pullB _ ℂ i f (a.bc j)) b.bc :=
  (b.expresses_castB ..).congr_left fun _ => postS_pullS ..

lemma expresses_shift (h : d + j = i)
    (a : (X.shift d).Frames s i m) (b : X.Frames s j n) :
    Expresses (shiftMat s h a.b b.b)
      (fun k => X.shiftB _ ℂ h (a.bc k)) b.bc :=
  (b.expresses_castB ..).congr_left fun _ => (shiftS_postS ..).symm

variable {m' : Type} [DecidableEq m'] [Fintype m']

lemma expresses_cross {Y : Cell (SchFT k)} (h : i + j = d)
    (a : X.Frames s i m) (b : Y.Frames s j m') (c : (X ⊗ Y).Frames s d n) :
    Expresses (crossMat s h a.b b.b c.b)
      (fun k => crossB _ ℂ h (a.bc k.1) (b.bc k.2)) c.bc := by
  refine (c.expresses_castB ..).congr_left ?_
  rintro ⟨j, j'⟩
  rw [Basis.tensorProduct_apply, TensorProduct.lift.tmul]
  exact postS_crossS (SFT.anFunctor (Sp.pt s)) ℚ (algebraMap ℚ ℂ) ..

variable [HBFinite]

lemma along_eq_toMatrix (f : Along Y X (Sp.map u)) (h : t.comp u = s)
    (a : X.Frames s i m) (b : Y.Frames t i n) :
    f.pullMat h a.b b.b =
      LinearMap.toMatrix a.bcBasis b.bcBasis (f.pullB ℂ i (Geo.hol_pt_comp h)) :=
  (expresses_along f h a b).unique
    ((Expresses.toMatrix ..).congr (by simp [bcBasis_apply]) (by simp [bcBasis_apply]))
    b.formsBasis_bc.linearIndependent

lemma pull_eq_toMatrix {Y : Cell (SchFT k)} (f : Y ⟶ X)
    (a : X.Frames s i m) (b : Y.Frames s i n) :
    pullMat s f a.b b.b =
      LinearMap.toMatrix a.bcBasis b.bcBasis (pullB _ ℂ i f) :=
  (expresses_pull f a b).unique
    ((Expresses.toMatrix ..).congr (by simp [bcBasis_apply]) (by simp [bcBasis_apply]))
    b.formsBasis_bc.linearIndependent

lemma shift_eq_toMatrix (h : d + j = i)
    (a : (X.shift d).Frames s i m) (b : X.Frames s j n) :
    shiftMat s h a.b b.b =
      LinearMap.toMatrix a.bcBasis b.bcBasis (X.shiftB _ ℂ h).toLinearMap :=
  (expresses_shift h a b).unique
    ((Expresses.toMatrix ..).congr (by simp [bcBasis_apply]) (by simp [bcBasis_apply]))
    b.formsBasis_bc.linearIndependent

lemma cross_eq_toMatrix {Y : Cell (SchFT k)} (h : i + j = d)
    (a : X.Frames s i m) (b : Y.Frames s j m') (c : (X ⊗ Y).Frames s d n) :
    crossMat s h a.b b.b c.b =
      LinearMap.toMatrix (a.bcBasis.tensorProduct b.bcBasis) c.bcBasis
        (TensorProduct.lift (crossB _ ℂ h)) :=
  (expresses_cross h a b c).unique
    ((Expresses.toMatrix_lift ..).congr (by simp [bcBasis_apply]) (by simp [bcBasis_apply]))
    c.formsBasis_bc.linearIndependent

end Frames
end OAI.NumberTheory.Transcendence.Cell
