module

public import OAI.Yamabe.Cohomology.SupportedHomotopy
import OAI.Yamabe.Cohomology.MatrixDeformation
import OAI.Yamabe.Fredholm.ProductOrientation

namespace OAI

/-!
# Local naturality of the Thom cocycle

`thom_change` allows changing transverse coordinates on two pullbacks,
when the first-order comparison has positive determinant. The cocycles
agree up to a coboundary supported on the common fiber. In particular
this handles comparisons of local generators between manifold charts.

`thom_prod` computes the product convention (first-factor-first).
-/

noncomputable section
namespace Yamabe.Cohomology.AlexanderSpanier

open Set Filter Topology Module Yamabe.Fredholm
open scoped unitInterval

variable {n m : ℕ}
variable {X : Type*} [TopologicalSpace X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace ThomCocycle

private theorem sign_prod (D : Fin n → ℝ) (hD : ∀ i, D i ≠ 0) :
    LinearOrientation.sign (∏ i, D i) = ∏ i, LinearOrientation.sign (D i) := by
  induction n with
  | zero => simp [LinearOrientation.sign_one]
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun i => LinearOrientation.sign (D i)),
      LinearOrientation.sign_mul (hD _) (Finset.prod_ne_zero_iff.mpr fun i _ => hD _),
      ih _ (fun _ => hD _)]

private theorem coord_linear
    (L : (Fin n → ℝ) ≃ₗ[ℝ] Fin n → ℝ)
    (f g : C(X, Fin n → ℝ)) (hg : ∀ x, g x = L (f x)) :
    CohomologousOn (f ⁻¹' {0}) (LinearOrientation.sign L.toLinearMap.det • coord f) (coord g) := by
  obtain ⟨D,h,hD,h0,h1,hz⟩ := diagonal_homotopy_apply L
  have hd : (∏ i, D i) ≠ 0 := by
    rw [hD]
    simpa using L.det.ne_zero
  have hdi (i) : D i ≠ 0 := Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ _)
  let k : C(X, Fin n → ℝ) := h.comp ((ContinuousMap.const X 0).prodMk f)
  have hk := coord_scale f k D hdi (fun x i => congrFun (h0 (f x)) i)
  rw [← hD, sign_prod D hdi, ← hk]
  let id : C(Fin n → ℝ, Fin n → ℝ) := .id _
  change CohomologousOn _ (coord (id.comp k)) (coord (id.comp g))
  rw [← coord_pull, ← coord_pull]
  exact CohomologousOn.homotopy k g (h.comp ((ContinuousMap.id I).prodMap f))
    (fun _ => rfl) (fun x => (h1 (f x)).trans (hg x).symm) (d_coord _)
    (fun t x hx => (hz t (f x)).mp (show id (h (t, f x)) = 0 from supp_coord id hx))

/-- Signed coordinates of a pullback are independent of ordered basis up to
a coboundary supported in the zero set. -/
public theorem signedCoord_change (o : LinearOrientation E) (b : Basis (Fin n) ℝ E)
    (c : Basis (Fin m) ℝ E) (f : C(X,E)) :
    CohomologousOn (f ⁻¹' {0}) (signedCoord o b f) (signedCoord o c f) := by
  have h : n = m := by
    simpa using (finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis c)
  subst m
  let L := b.equivFun.symm.trans c.equivFun
  have hdet : L.toLinearMap.det = c.det b := by
    rw [← LinearMap.det_toMatrix', Basis.det_apply]
    congr 1
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change c.equivFun (b.equivFun.symm (Pi.single j 1)) i = _
    rw [Basis.equivFun_symm_single]
    rfl
  have hh := (coord_linear L (vec b f) (vec c f) (fun x => by
    simp [vec_apply, L])).sign_smul (o /ₛ LinearOrientation.basis c)
  rw [hdet, ← LinearOrientation.sdiv_basis, sdiv_comm (LinearOrientation.basis b), ← mul_smul, sdiv_mul_sdiv_cancel] at hh
  refine hh.mono ?_
  intro x hx
  change b.equivFun (f x) = 0 at hx
  exact (map_eq_zero_iff _ b.equivFun.injective).mp hx

/-- Thom representative can be computed after pullback with any ordered basis. -/
public theorem pull_thom_basis (o : LinearOrientation E) (x : E) (f : C(X,E))
    (b : Basis (Fin n) ℝ E) :
    CohomologousOn (f ⁻¹' {x})
      (cochainComplex.pull f (thom o x)) (signedCoord o b (center f x)) := by
  rw [pull_thom]
  exact (signedCoord_change ..).mono (fun z hz => sub_eq_zero.mp (show f z - x = 0 from hz))

end ThomCocycle

open ThomCocycle

public theorem thom_linear (o : LinearOrientation E) (x : E) (y : F)
    (f : C(X,E)) (g : C(X,F)) (L : E ≃ₗ[ℝ] F)
    (h : ∀ z, g z - y = L (f z - x)) :
    CohomologousOn (f ⁻¹' {x})
      (cochainComplex.pull f (thom o x)) (cochainComplex.pull g (thom (LinearOrientation.map L o) y)) := by
  let b := finBasis ℝ E
  have hv : vec (b.map L) (center g y) = vec b (center f x) :=
    ContinuousMap.ext fun z => by
      rw [vec_apply, vec_apply, Basis.map_equivFun]
      change b.equivFun (L.symm (g z - y)) = _
      rw [h, LinearEquiv.symm_apply_apply]
      rfl
  have hh := (pull_thom_basis (LinearOrientation.map L o) y g (b.map L)).symm
  rw [signedCoord, hv, ← LinearOrientation.map_basis, SignEquiv.sdiv_apply] at hh
  rw [pull_thom f]
  refine hh.mono ?_
  intro z hz
  apply mem_preimage.mpr
  apply mem_singleton_iff.mpr
  rw [← sub_eq_zero, ← map_eq_zero_iff _ L.injective, ← h]
  exact sub_eq_zero.mpr hz

/-- Local naturality under first-order changes of coordinates. -/
public theorem thom_change (o : LinearOrientation E) (x : E) (y : F)
    (f : C(X,E)) (g : C(X,F)) (L : E ≃L[ℝ] F)
    (hfg : ∀ z, f z = x ↔ g z = y)
    (h : ∀ z, f z = x →
      (fun u => g u - y - L (f u - x)) =o[𝓝 z] (fun u => f u - x)) :
    CohomologousOn (f ⁻¹' {x})
      (cochainComplex.pull f (thom o x))
      (cochainComplex.pull g (thom (LinearOrientation.map L.toLinearEquiv o) y)) := by
  let k : C(X,F) := ⟨fun z => L (f z - x),
    L.continuous.comp (f.continuous.sub continuous_const)⟩
  have hk z : k z = 0 ↔ f z = x :=
    (map_eq_zero_iff _ L.injective).trans sub_eq_zero
  refine (thom_linear o x 0 f k L.toLinearEquiv (fun z => sub_zero (k z))).trans ?_
  rw [← pull_thom_center _ _ g]
  have hg z : center g y z = 0 → k z = 0 :=
    fun hz => (hk z).mpr ((hfg z).mpr (sub_eq_zero.mp hz))
  have ho z (hz : k z = 0) :
      (fun u => center g y u - k u) =o[𝓝 z] k := by
    refine (h z ((hk z).mp hz)).trans_isBigO
      (Asymptotics.isBigO_of_le' (c := ‖L.symm.toContinuousLinearMap‖) _ ?_)
    intro u
    simpa [k] using L.symm.toContinuousLinearMap.le_opNorm (k u)
  exact (CohomologousOn.pull_near _ _ hg ho (d_thom ..) (supp_thom ..)).mono
    (fun z hz => (hk z).mp hz)

namespace ThomCocycle

private theorem signedCoord_prod (o : LinearOrientation E) (p : LinearOrientation F)
    (b : Basis (Fin n) ℝ E) (c : Basis (Fin m) ℝ F) (f : C(X,E)) (g : C(X,F)) :
    signedCoord (LinearOrientation.prod o p) (LinearOrientation.basisProd b c) (f.prodMk g) =
      signedCoord o b f * signedCoord p c g := by
  rw [signedCoord, signedCoord, signedCoord, smul_mul_smul_comm, ← LinearOrientation.prod_basis, SignEquiv.sdiv₂]
  congr 1
  apply coord_add
  · intro x i
    rw [vec_apply, vec_apply, Basis.equivFun_apply, Basis.equivFun_apply,
      LinearOrientation.basisProd, Basis.repr_reindex_apply, finSumFinEquiv_symm_apply_castAdd,
      Basis.prod_repr_inl]
    rfl
  · intro x i
    rw [vec_apply, vec_apply, Basis.equivFun_apply, Basis.equivFun_apply,
      LinearOrientation.basisProd, Basis.repr_reindex_apply, finSumFinEquiv_symm_apply_natAdd,
      Basis.prod_repr_inr]
    rfl

end ThomCocycle

/-- The Thom cocycle of a product agrees at the level of supported
cohomology with the cup product in first-factor-first order. -/
public theorem thom_prod (o : LinearOrientation E) (p : LinearOrientation F) (x : E) (y : F) :
    CohomologousOn {(x,y)} (thom (LinearOrientation.prod o p) (x,y))
      (cochainComplex.pull .fst (thom o x) * cochainComplex.pull .snd (thom p y)) := by
  rw [pull_thom, pull_thom, ← signedCoord_prod,
      ← cochainComplex.pull_id (thom (LinearOrientation.prod o p) _)]
  exact pull_thom_basis _ _ (.id _) _

end Yamabe.Cohomology.AlexanderSpanier

end

end OAI
