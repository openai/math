module

public import OAI.NumberTheory.Transcendence.Geo.Affine.Stabilize
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Complex
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate

/-! # Pair systems and quiver arrows -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Module Matrix

namespace OAI.NumberTheory.Transcendence

open Groups

variable {K : Type} [Field K]

namespace Gauge

open Cell TopAffine

variable {s : K →+* ℂ} (g : Gauge s) [HBFinite]

def actTwist (X : Cell (SchFT K)) (n t : ℤ) :
    Module.End ℂ (X.HB (Sp.pt s) ℂ n) :=
  (g.chi⁻¹ ^ t) • g.actB X n

variable {X Y : Cell (SchFT K)}
local notation "σ" => Sp.pt s

lemma actTwist_pull (f : X ⟶ Y) (n t : ℤ) (x) :
    g.actTwist X n t (pullB σ ℂ n f x) =
      pullB σ ℂ n f (g.actTwist Y n t x) := by
  simp only [actTwist, LinearMap.smul_apply, g.actB_pull, map_smul]

lemma actTwist_cross {i j n} (h : i+j=n) (t u : ℤ)
    (x : X.HB σ ℂ i) (y : Y.HB σ ℂ j) :
    g.actTwist (X ⊗ Y) n (t+u) (crossB σ ℂ h x y) =
      crossB σ ℂ h (g.actTwist X i t x) (g.actTwist Y j u y) := by
  simp only [actTwist, LinearMap.smul_apply, g.actB_cross,
    zpow_add₀ (inv_ne_zero g.chi_ne_zero), map_smul, smul_smul]
  rw [mul_comm]

lemma actTwist_lefschetz (x) :
    g.actTwist (single (Gm K)) 1 1 x = x := by
  rw [actTwist, LinearMap.smul_apply, g.actB_Gm, zpow_one, inv_smul_smul₀ g.chi_ne_zero]

lemma compatible_actTwist :
    PairVertex.Compatible s (fun X n t => (g.actTwist X n t).toAddMonoidHom) where
  pull := g.actTwist_pull
  shift _ _ _ _ _ _ _ := by
    simp only [LinearMap.toAddMonoidHom_coe, actTwist, LinearMap.smul_apply,
      g.actB_shift, map_smul]
  stab _ _ _ _ := by
    simp only [LinearMap.toAddMonoidHom_coe, g.actTwist_cross, g.actTwist_lefschetz]

end Gauge

namespace TopAffine.PairVertex
open Cell

variable (s : K →+* ℂ) (V W : PairVertex K)
variable {m l : Type}

local notation "σ" => Sp.pt s

abbrev BasisQ (m : Type) := Basis m ℚ (V.H s ℚ)

abbrev basisB (b : V.BasisQ s m) : V.obj.BBasis s V.n m :=
  b.map (V.pairIso s ℚ).symm

abbrev basisC [HBFinite] (b : V.BasisQ s m) : Basis m ℂ (V.HB s ℂ) :=
  V.obj.castBasis σ V.n ℚ ℂ (V.basisB s b)

variable [DecidableEq m] [Fintype m] [DecidableEq l] [Fintype l]

abbrev system (b : V.BasisQ s m) : GSys s m :=
  (V.obj.gsys s V.n (V.basisB s b)).tateTwist (GSys.tate s) V.t

lemma isNori_system (b : V.BasisQ s m) :
    IsNori s (V.system s b) :=
  (tensorClosed_isNori s).tateTwist (isNori_gsys ..) (GSys.isNori_tate s) _

variable [HBFinite]

lemma system_T (b : V.BasisQ s m) (g : Gauge s) :
    ((V.system s b).T g).val =
      LinearMap.toMatrix (V.basisC s b) (V.basisC s b)
        (g.actTwist V.obj V.n V.t) := by
  rw [Gauge.actTwist, map_smul]
  unfold basisC
  rw [g.matrix_actB, system, RSys.tateTwist_T, gsys_T]
  rw [gl_smul_val, Units.val_zpow_eq_zpow_val, GSys.tate_gl1, Gauge.val_gl]

variable {s V W}

omit [DecidableEq l] in
lemma toMatrix_coord (a : V.BasisQ s m) (b : W.BasisQ s l)
    (f : V.H s ℚ →ₗ[ℚ] W.H s ℚ) (g : V.HB s ℂ →ₗ[ℂ] W.HB s ℂ)
    (hg : ∀ x, W.obj.castB σ W.n ℚ ℂ (coord s ℚ f x) =
      g (V.obj.castB σ V.n ℚ ℂ x)) :
    LinearMap.toMatrix (V.basisC s a) (W.basisC s b) g =
      (LinearMap.toMatrix a b f).map (algebraMap ℚ ℂ) := by
  ext i j
  rw [LinearMap.toMatrix_apply, map_apply, LinearMap.toMatrix_apply]
  unfold basisC
  rw [castBasis_apply, ← hg, castBasis_repr]
  unfold basisB
  rw [Basis.map_apply, Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, pairIso_coord, LinearEquiv.apply_symm_apply]

omit [DecidableEq l] in
lemma UniformArrow.coord_matrix [KunB]
    {f : Family s V W} (hf : UniformArrow f)
    (a : V.BasisQ s m) (b : W.BasisQ s l) :
    LinearMap.toMatrix (V.basisC s a) (W.basisC s b) (coord s ℂ (f ℂ)) =
      (LinearMap.toMatrix a b (f ℚ)).map (algebraMap ℚ ℂ) :=
  toMatrix_coord _ _ _ _ (hf.natural (compatible_post (algebraMap ℚ ℂ)))

lemma isHom_arrow [KunB] {f : V.H s ℚ →ₗ[ℚ] W.H s ℚ}
    (hf : StableArrow s ℚ V W f)
    (a : V.BasisQ s m) (b : W.BasisQ s l) :
    (V.system s a).IsHom (W.system s b)
      ((LinearMap.toMatrix a b f).map (algebraMap ℚ ℂ)) := by
  obtain ⟨f,hu,rfl⟩ := uniform hf
  refine GSys.isHom_map (fun g => ?_)
  rw [← hu.coord_matrix a b, system_T, system_T,
    LinearMap.toMatrix_square_iff]
  exact fun x => (hu.natural g.compatible_actTwist x).symm

omit [HBFinite] in
lemma _root_.OAI.NumberTheory.Transcendence.Cell.gsys_eq_of_pull
    {X Y : Cell (SchFT K)} (f : X ⟶ Y) {n}
    (a : Y.BBasis s n m) (b : X.BBasis s n m)
    (h : ∀ j, pullB σ ℚ n f (a j) = b j) :
    Y.gsys s n a = X.gsys s n b := by
  refine RSys.ext rfl (funext fun g => Units.ext ?_)
  have e := (isHom_gsys_pull s f a b).comm g
  have hm : pullMat s f a b = 1 := by
    ext i j
    rw [pullMat, LinearMap.toMatrixOver_apply, h, Basis.repr_self]
    by_cases i=j
    · subst_vars; simp
    · simp [*, one_apply, Ne.symm]
  rwa [hm, one_mul, mul_one] at e

omit [HBFinite]

abbrev Boundary (V W : PairVertex K) := PairBoundary (SFT.prodFunctor _) V.i W.i

abbrev prodV (V W : PairVertex K) (b : Boundary V W) [IsClosedImmersion b.toI.hom] :
    PairVertex K := of b.toI (V.n + W.n) (V.t + W.t)

lemma isHom_cross {b : Boundary V W} [IsClosedImmersion b.toI.hom]
    (hb : b.Admits σ ℚ) {p : Type} [DecidableEq p] [Fintype p]
    (a : V.BasisQ s m) (c : W.BasisQ s l) (d : (V.prodV W b).BasisQ s p) :
    ((V.system s a).tens (W.system s c)).IsHom ((V.prodV W b).system s d)
      (LinearMap.toMatrixOver (algebraMap ℚ ℂ) (a.tensorProduct c) d
        (TensorProduct.lift (hb.extCupB (show V.n+W.n=_ from rfl)))) := by
  let d' : (V.obj ⊗ W.obj).BBasis s (V.n + W.n) p :=
    d.map (hb.pairPairB _).symm
  have h := isHom_gsys_cross s (show V.n+W.n=_ from rfl)
    (V.basisB s a) (W.basisB s c) d'
  unfold system
  have eq := gsys_eq_of_pull b.tensorToPair ((V.prodV W b).basisB s d) d' (by
    intro j
    rfl)
  erw [eq, RSys.tens_tateTwist]
  apply RSys.IsHom.tateTwist
  convert! h using 1
  ext i ⟨j,k⟩
  rw [crossMat, LinearMap.toMatrixOver_apply, LinearMap.toMatrixOver_apply,
    Basis.tensorProduct_apply, Basis.tensorProduct_apply,
    TensorProduct.lift.tmul, TensorProduct.lift.tmul]
  rfl


lemma finite_H [Cell.HBFinite] (V : PairVertex K) :
    FiniteDimensional ℚ (V.H s ℚ) :=
  Module.Finite.equiv (V.pairIso s ℚ)

end TopAffine.PairVertex

end OAI.NumberTheory.Transcendence
