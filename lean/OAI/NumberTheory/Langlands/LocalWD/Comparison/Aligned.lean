module

public import OAI.NumberTheory.Langlands.LocalWD.Comparison.FrameExists

/-!
# Restriction of comparison frames

Applied to finite extensions of local fields. Also describes how,
if a transition involves the restriction of a frame, that gives
extra covariance properties (for use in induction).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD.Comparison

open Filter Matrix WeilDegree

variable {k G G' W W' S : Type} [Field k] [CharZero k] [Group G] [Group G']
  [Group W] [TopologicalSpace W] [WeilDegree W]
  [Group W'] [TopologicalSpace W'] [WeilDegree W']
  [CommRing S] [Algebra k S]
  (C : Comparison k G W S) (C' : Comparison k G' W' S) (g : G' →* G) (j : W' →* W)

/-- Compatible comparison rings for a subgroup situation. -/
structure Aligned where
  π (w) : C.π (j w) = g (C'.π w)
  s (w) : C.s (j w) = C'.s w
  d : C.d = C'.d
  u : C'.J → C.J
  small : map u C'.small = C.small
  τ (i) : C.τ (u i) = g (C'.τ i)
  t (i) : C.t (u i) = C'.t i

namespace Aligned

variable {C C' g j} (h : C.Aligned C' g j) (hj : Compatible j)
  {X : FRep k G} {D : WD k W}

def restrict (F : C.Frame X D) : C'.Frame (X.comp g) (D.comp j hj) where
  m := F.m
  n := F.n
  b := F.b
  c := F.c
  Y := F.Y
  inv := F.inv
  smooth := by
    have hu : Tendsto h.u C'.small C.small := h.small.le
    filter_upwards [hu.eventually F.smooth] with i hi
    rw [h.τ, h.t] at hi
    exact hi
  weil w := by
    have := F.weil (j w)
    rw [h.π, h.s] at this
    exact this
  mono := by rw [← h.d]; exact F.mono

include h

theorem hasFrame (F : C.HasFrame X D) : C'.HasFrame (X.comp g) (D.comp j hj) := by
  obtain ⟨F⟩ := F
  exact ⟨h.restrict hj F⟩

variable {X' : FRep k G'} {D' : WD k W'}
  (F : C.Frame X D) (F' : C'.Frame X' D') (f : (X.comp g).Hom X')

/-- WD realization of the arrow between these frames. -/
def arrow : (D.comp j hj).Hom D' :=
  (h.restrict hj F).map F' f

omit [CharZero k] [TopologicalSpace W] [WeilDegree W] [TopologicalSpace W'] [WeilDegree W'] in
private theorem const (x : S) (hx : ∀ᶠ i in C'.small, C'.t i x = x) :
    ∀ w, C.s w x = x := by
  refine (C.rigidity x ?_).2.1
  rw [← h.small, eventually_map]
  exact hx.mono fun i hi => by rwa [h.t]

private theorem tconst (w : W) :
    ((h.restrict hj F).T F'.toWeilFrame f).map (C.s w) = (h.restrict hj F).T F'.toWeilFrame f :=
  Matrix.ext fun a b => h.const _ (((h.restrict hj F).T_smooth F'.toWeilFrame f).mono
    fun _ hi => congrArg (fun M => M a b) hi) w

theorem arrow_covariance (w : W) :
    (F'.Y.map (C.s w)).map C'.eps *
      mat C'.L F.c F'.c ((h.arrow hj F F' f).r.toLinearMap ∘ₗ D.r.ρ w⁻¹) =
    mat C'.L F.b F'.b (f.toLinearMap ∘ₗ X.ρ (C.π w)⁻¹) * F.Y.map C'.eps := by
  let M : Matrix F'.n F.n S := (h.restrict hj F).T F'.toWeilFrame f
  have hM : F'.Y * M = mat S F.b F'.b f.toLinearMap * F.Y :=
    (h.restrict hj F).mul_T F'.toWeilFrame f
  have hMy : F'.Y.map (C.s w) * M =
      mat S F.b F'.b f.toLinearMap * F.Y.map (C.s w) := by
    have : M.map (C.s w) = M := h.tconst hj F F' f w
    rw [← this, ← Matrix.map_mul, hM, Matrix.map_mul, map_mat]
  have he : F.Y.map (C.s w) * mat S F.c F.c (D.r.ρ w⁻¹) =
      mat S F.b F.b (X.ρ (C.π w)⁻¹) * F.Y := by
    conv_lhs =>
      rw [← Matrix.one_mul (F.Y.map _), ← mat_inv_action X F.b (C.π w),
          Matrix.mul_assoc (mat S _ _ _), F.weil]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, mat_action_inv, Matrix.mul_one]
  have hT : F'.Y.map (C.s w) * (M * mat S F.c F.c (D.r.ρ w⁻¹)) =
      mat S F.b F'.b (f.toLinearMap ∘ₗ X.ρ (C.π w)⁻¹) * F.Y := by
    rw [← Matrix.mul_assoc, hMy, Matrix.mul_assoc, he, ← Matrix.mul_assoc, mat_comp F.b]
  have hspec : M.map C'.eps = mat C'.L F.c F'.c (h.arrow hj F F' f).r.toLinearMap :=
    ((h.restrict hj F).mat_wmap F'.toWeilFrame f).symm
  have heq := congrArg (fun Z => Z.map C'.eps) hT
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hspec, map_mat, map_mat] at heq
  rw [mat_comp F.c, heq]

section
variable {U V L m n : Type} [Field L] [Algebra k L] [Fintype m] [Fintype n] [DecidableEq m]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  (b : Module.Basis m k U) (c : Module.Basis n k V)

omit h [CharZero k] in
private theorem project (z : m → L) (p : L →ₗ[k] k) (f : U →ₗ[k] V)
    (hz : (mat L b c f).mulVec z = 0) :
    f (b.equivFun.symm (p ∘ z)) = 0 := by
  apply c.equivFun.injective
  rw [map_zero]
  rw [show c.equivFun (f _) = LinearMap.toMatrix b c f *ᵥ b.equivFun (b.equivFun.symm (p ∘ z))
      from (LinearMap.toMatrix_mulVec_repr ..).symm, LinearEquiv.apply_symm_apply]
  funext i
  have hzi := congrFun hz i
  change ∑ j, (algebraMap k L (LinearMap.toMatrix b c f i j)) * z j = 0 at hzi
  change ∑ j, _ = 0
  simpa only [← Algebra.smul_def, map_sum, map_smul, map_zero] using! congrArg p hzi

omit h [CharZero k] in
private theorem liftVec (u : U) (f : U →ₗ[k] V) (hu : f u = 0) :
    mat L b c f *ᵥ (algebraMap k L ∘ b.equivFun u) = 0 := by
  have hm : LinearMap.toMatrix b c f *ᵥ b.equivFun u = c.equivFun (f u) :=
    LinearMap.toMatrix_mulVec_repr b c f u
  rw [hu, map_zero] at hm
  funext i
  have hi := congrFun hm i
  change ∑ j, _ = 0 at hi
  change ∑ j, _ = 0
  simpa only [map_sum, map_mul, map_zero] using! congrArg (algebraMap k L) hi

end

theorem arrow_separates
    (hsep : ∀ x : X, (∀ w, f (X.ρ (C.π w)⁻¹ x) = 0) → x = 0)
    (x : D) (hx : ∀ w, h.arrow hj F F' f (D.r.ρ w⁻¹ x) = 0) :
    x = 0 := by
  let y := algebraMap k C'.L ∘ F.c.equivFun x
  let z := F.Y.map C'.eps *ᵥ y
  have hz (w : W) :
      mat C'.L F.b F'.b (f.toLinearMap ∘ₗ X.ρ (C.π w)⁻¹) *ᵥ z = 0 := by
    dsimp only [z]
    rw [mulVec_mulVec, ← h.arrow_covariance hj F F' f, ← mulVec_mulVec]
    apply (congrArg _ (liftVec F.c F'.c x _ (hx w))).trans
    exact mulVec_zero _
  have hz₀ : z = 0 := by
    funext i
    by_contra hn
    obtain ⟨p, hp⟩ := Module.Projective.exists_dual_ne_zero k hn
    have he : F.b.equivFun.symm (p ∘ z) = 0 := hsep _ fun w => project _ _ z p _ (hz w)
    rw [EmbeddingLike.map_eq_zero_iff] at he
    exact hp (congrFun he i)
  have hy : y = 0 := by
    have hi := F.inv.map C'.eps
    calc
      y = hi.inv *ᵥ z := by dsimp only [z]; rw [mulVec_mulVec, hi.inv_mul, one_mulVec]
      _ = 0 := by rw [hz₀, mulVec_zero]
  apply F.c.equivFun.injective
  rw [map_zero]
  funext i
  exact (map_eq_zero _).mp (congrFun hy i)

end Aligned
end OAI.NumberTheory.Langlands.LocalWD.Comparison
