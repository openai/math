module

public import OAI.NumberTheory.Langlands.WD.Defs
public import OAI.NumberTheory.Langlands.LocalWD.Matrix

/-!
# Comparing Galois representations with WD pairs

A general formalism used for both realizations (over and away from
the coefficient prime).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD

open Filter Module

variable {k G W S : Type} [Field k] [CommRing S] [Algebra k S]

variable (k G W S) in
/-- Comparison ring with actions measuring smoothness, Weil action,
monodromy derivation, and a specialization. -/
structure Comparison where
  J : Type
  small : Filter J
  τ : J → G
  t : J → (S →ₐ[k] S)
  π : W → G
  s : W → (S →ₐ[k] S)
  d : Derivation k S S
  L : Type
  [fld : Field L]
  [alg : Algebra k L]
  eps : S →ₐ[k] L
  rigidity : ∀ x, (∀ᶠ j in small, t j x = x) →
    d x = 0 ∧ (∀ w, s w x = x) ∧ ∃ y, algebraMap k L y = eps x

attribute [instance] Comparison.fld Comparison.alg

namespace Comparison

variable [Group G] [Group W]

variable (C : Comparison k G W S)

/-- A frame (without monodromy condition). -/
structure WeilFrame (X : FRep k G) (V : FRep k W) where
  m : Type
  n : Type
  [fm : Fintype m]
  [fn : Fintype n]
  [dm : DecidableEq m]
  [dn : DecidableEq n]
  b : Basis m k X
  c : Basis n k V
  Y : Matrix m n S
  inv : MatInv Y
  smooth : ∀ᶠ j in C.small, mat S b b (X.ρ (C.τ j)) * Y.map (C.t j) = Y
  weil : ∀ w, mat S b b (X.ρ (C.π w)) * Y.map (C.s w) = Y * mat S c c (V.ρ w)

attribute [instance] WeilFrame.fm WeilFrame.fn WeilFrame.dm WeilFrame.dn

variable [CharZero k] [TopologicalSpace W] [WeilDegree W] in
/-- A frame comparing a representation and a WD pair. -/
structure Frame (X : FRep k G) (D : WD k W) extends C.WeilFrame X D.r where
  mono : Y.map C.d = Y * mat S c c D.N

variable {C} {X X' X'' : FRep k G} {V V' V'' : FRep k W}

namespace WeilFrame

variable (F : C.WeilFrame X V) (F' : C.WeilFrame X' V') (F'' : C.WeilFrame X'' V'')
  (f : X.Hom X') (g : X'.Hom X'')

include F in
theorem dim : V.dim = X.dim := by
  rw [FRep.dim, FRep.dim, finrank_eq_card_basis F.b, finrank_eq_card_basis F.c]
  exact (F.inv.map C.eps).card_eq.symm

/-- Transition matrix, via an intertwiner. -/
def T : Matrix F'.n F.n S :=
  F'.inv.inv * (mat S F.b F'.b f.toLinearMap * F.Y)

theorem mul_T : F'.Y * F.T F' f = mat S F.b F'.b f.toLinearMap * F.Y := by
  rw [T, ← Matrix.mul_assoc, F'.inv.mul_inv, Matrix.one_mul]

private theorem T_semilinear (h : G) (φ : S →ₐ[k] S) :
    mat S F'.b F'.b (X'.ρ h) * F'.Y.map φ * (F.T F' f).map φ =
      mat S F.b F'.b f.toLinearMap * (mat S F.b F.b (X.ρ h) * F.Y.map φ) := by
  rw [Matrix.mul_assoc, ← Matrix.map_mul, mul_T, Matrix.map_mul, map_mat,
    ← Matrix.mul_assoc, ← mat_comp, ← f.isIntertwining', mat_comp F.b, Matrix.mul_assoc]

theorem T_smooth :
    ∀ᶠ j in C.small, (F.T F' f).map (C.t j) = F.T F' f := by
  filter_upwards [F.smooth, F'.smooth] with j h h'
  apply F'.inv.cancel_left
  rw [mul_T, ← h', F.T_semilinear, h]

theorem T_rigid (i : F'.n) (j : F.n) :
    C.d (F.T F' f i j) = 0 ∧ (∀ w, C.s w (F.T F' f i j) = F.T F' f i j) ∧
      ∃ y, algebraMap k C.L y = C.eps (F.T F' f i j) :=
  C.rigidity _ ((F.T_smooth F' f).mono fun _ e => Matrix.ext_iff.mpr e i j)

theorem T_const (w : W) : (F.T F' f).map (C.s w) = F.T F' f := by
  ext i j
  exact (F.T_rigid F' f i j).2.1 w

theorem T_weil (w : W) : F.T F' f * mat S F.c F.c (V.ρ w) =
    mat S F'.c F'.c (V'.ρ w) * F.T F' f := by
  have h := F.T_semilinear F' f (C.π w) (C.s w)
  rw [weil, T_const, weil, ← Matrix.mul_assoc _ F.Y, ← mul_T, Matrix.mul_assoc,
    Matrix.mul_assoc] at h
  exact F'.inv.cancel_left h.symm

theorem exists_wmap :
    ∃ u : V.Hom V', mat C.L F.c F'.c u.toLinearMap = (F.T F' f).map C.eps := by
  obtain ⟨u, hu⟩ := exists_mat (b := F.c) (c := F'.c) ((F.T F' f).map C.eps)
    (fun i j => (F.T_rigid F' f i j).2.2)
  refine ⟨⟨u, fun w => mat_injective (R := C.L) (b := F.c) (c := F'.c) ?_⟩, hu⟩
  have h := congrArg (·.map C.eps) (F.T_weil F' f w)
  simp only [Matrix.map_mul, map_mat, ← hu] at h
  rw [mat_comp F.c, mat_comp F'.c]
  exact h

/-- Map on the Weil module induced by a Galois intertwiner. -/
def wmap : V.Hom V' := (F.exists_wmap F' f).choose

theorem mat_wmap :
    mat C.L F.c F'.c (F.wmap F' f).toLinearMap = (F.T F' f).map C.eps :=
  (F.exists_wmap F' f).choose_spec

theorem natural :
    F'.Y.map C.eps * mat C.L F.c F'.c (F.wmap F' f).toLinearMap =
      mat C.L F.b F'.b f.toLinearMap * F.Y.map C.eps := by
  rw [mat_wmap, ← Matrix.map_mul, mul_T, Matrix.map_mul, map_mat]

theorem wmap_rank :
    finrank k (LinearMap.range (F.wmap F' f).toLinearMap) =
      finrank k (LinearMap.range f.toLinearMap) := by
  have e := congrArg Matrix.rank (F.natural F' f)
  rwa [(F'.inv.map C.eps).mul_rank, (F.inv.map C.eps).rank_mul, mat_rank, mat_rank] at e

theorem wmap_eq {u : V.Hom V'}
    (h : F'.Y.map C.eps * mat C.L F.c F'.c u.toLinearMap =
      mat C.L F.b F'.b f.toLinearMap * F.Y.map C.eps) : F.wmap F' f = u :=
  Representation.IntertwiningMap.ext (mat_injective
    ((F'.inv.map C.eps).cancel_left ((F.natural F' f).trans h.symm)))

open Representation.IntertwiningMap

theorem wmap_id : F.wmap F (.id _) = .id _ := by
  apply wmap_eq
  simp only [toLinearMap_id, mat_id, Matrix.mul_one, Matrix.one_mul]

theorem wmap_comp :
    F.wmap F'' (g.comp f) = (F'.wmap F'' g).comp (F.wmap F' f) := by
  apply wmap_eq
  rw [comp_toLinearMap, comp_toLinearMap, mat_comp F'.c, mat_comp F'.b, ← Matrix.mul_assoc,
    natural, Matrix.mul_assoc, natural, Matrix.mul_assoc]

theorem wmap_add (f' : X.Hom X') :
    F.wmap F' (f + f') = F.wmap F' f + F.wmap F' f' := by
  apply wmap_eq
  simp only [add_toLinearMap, map_add, Matrix.mul_add, natural, Matrix.add_mul]

theorem wmap_smul (a : k) : F.wmap F' (a • f) = a • F.wmap F' f := by
  apply wmap_eq
  simp only [toLinearMap_smul, map_smul, Matrix.mul_smul, natural, Matrix.smul_mul]

theorem transition_leftInverse (F' : C.WeilFrame X V') :
    Function.LeftInverse (F'.wmap F (.id _)) (F.wmap F' (.id _)) := by
  have h : (F'.wmap F (.id _)).comp (F.wmap F' (.id _)) = .id _ := by
    rw [← wmap_comp]
    exact F.wmap_id
  exact fun x => DFunLike.congr_fun h x

theorem transition_bijective (F' : C.WeilFrame X V') :
    Function.Bijective (F.wmap F' (.id _)) :=
  ⟨(F.transition_leftInverse F').injective, (F'.transition_leftInverse F).surjective⟩

include F in
theorem iso (F' : C.WeilFrame X V') : V.Iso V' :=
  ⟨(F.wmap F' (.id _)).ofBijective (F.transition_bijective F')⟩

end WeilFrame

namespace Frame

variable [CharZero k] [TopologicalSpace W] [WeilDegree W]
  {D D' : WD k W} (F : C.Frame X D) (F' : C.Frame X' D') (f : X.Hom X')

theorem T_mono :
    F.T F'.toWeilFrame f * mat S F.c F.c D.N =
      mat S F'.c F'.c D'.N * F.T F'.toWeilFrame f := by
  have h : (F.T F'.toWeilFrame f).map C.d = 0 := by
    ext i j
    exact (F.T_rigid F'.toWeilFrame f i j).1
  have e := congrArg (·.map C.d) (F.mul_T F'.toWeilFrame f)
  simp only [deriv_mul, mono, h, deriv_mat, Matrix.mul_zero, add_zero, Matrix.zero_mul,
    zero_add] at e
  apply F'.inv.cancel_left
  rw [← Matrix.mul_assoc, F.mul_T, Matrix.mul_assoc, ← e, Matrix.mul_assoc]

/-- WD map induced by a Galois intertwiner. -/
def map : D.Hom D' where
  r := F.wmap F'.toWeilFrame f
  map_N' := by
    let u := (F.wmap F'.toWeilFrame f).toLinearMap
    suffices u ∘ₗ D.N = D'.N ∘ₗ u from DFunLike.congr_fun this
    apply mat_injective (R := C.L) (b := F.c) (c := F'.c)
    rw [mat_comp F.c, mat_comp F'.c, F.mat_wmap]
    simpa only [Matrix.map_mul, map_mat] using congrArg (·.map C.eps) (F.T_mono F' f)

include F in
/-- Uniqueness of WD realization up to isomorphism. -/
theorem iso (F' : C.Frame X D') : D.Iso D' :=
  ⟨.ofBijective (F.map F' (.id _)) (F.transition_bijective F'.toWeilFrame)⟩

end Frame

end Comparison

end OAI.NumberTheory.Langlands.LocalWD
