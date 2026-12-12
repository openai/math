module

public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Averages
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Jets
import OAI.NumberTheory.Transcendence.Curves.Taylor.FiberMap

/-! # Galois covariance -/

@[expose] public noncomputable section

open Equiv
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {L : Line ℚ}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

open Places

namespace Build
open PowerSeries

lemma lift_coeff (P : Vertex A Z) (x : P.Sheets) (b : A) (n : ℕ) :
    coeff n (lift P.toPoint x P.path 0 b) =
      P.slope ^ n * x.val (A.hasse n b) := by
  let f (z) := Ride P.toPoint x z b
  have hf : AnalyticAt ℂ (fun s => f (P.z + s)) 0 :=
    (show AnalyticAt ℂ f (P.z + 0) by
      rw [add_zero]
      exact analytic_ride P.toPoint x b (seg_self _)).comp
        (f := fun s => P.z + s) (analyticAt_const.add analyticAt_id)
  change coeff n (taylorSeries 0 (fun s => f (P.z + s * P.slope))) = _
  rw [Leakage.coeff_taylor_scale hf, taylorSeries_comp_const_add, add_zero]
  exact congrArg (P.slope ^ n * ·) (by rw [show taylorSeries P.z f = _
    from series_ride _ x b, Cover.coeff_taylor])

lemma series_path (P : Vertex A Z) :
    taylorSeries 0 P.path = C P.z + X * C P.slope := by
  unfold Vertex.path
  rw [taylorSeries_fun_add, taylorSeries_const,
    taylorSeries_fun_mul, taylorSeries_fun_id, taylorSeries_const, map_zero, add_zero]
    <;> fun_prop

private abbrev r (σ : Arch) := σ.toAlgHom.toRingHom

variable {σ : Arch} {e f g : Perm Z} {P P' Q Q' : Vertex A Z}

private abbrev τ (h : Vertex.Mirror σ e f P P') :
    P.Sheets ≃ P'.Sheets :=
  A.mapFiberOf (r σ) (Subsingleton.elim _ _) h.1

private lemma map_lift (h : Vertex.Mirror σ e f P P') (x : P.Sheets) :
    map (r σ) ∘ lift P.toPoint x P.path 0 =
      lift P'.toPoint (τ h x) P'.path 0 := by
  funext b
  ext n
  rw [Function.comp_apply, coeff_map, lift_coeff, lift_coeff, map_mul, map_pow]
  rw [show r σ P.slope = _ from h.2.1]
  erw [τ, Cover.mapFiberOf_apply]

private lemma map_path (h : Vertex.Mirror σ e f P P') :
    map (r σ) (taylorSeries 0 P.path) = taylorSeries 0 P'.path := by
  rw [series_path, series_path, map_add, map_mul, map_X, map_C, map_C]
  rw [show r σ P.slope = _ from h.2.1, show r σ P.z = _ from h.1]

private lemma map_curl (hp : Vertex.Mirror σ e f P P')
    (hq : Vertex.Mirror σ e g Q Q') (x : P.Sheets) (y : Q.Sheets) (D j i n) :
    r σ (coeff n (curl P Q D j i x y)) =
      coeff n (curl P' Q' D j i (τ hp x) (τ hq y)) := by
  rw [← coeff_map, curl, map_join, map_lift hp, map_lift hq, map_path hq]
  rfl

private lemma mark (h : Vertex.Mirror σ e f P P') (x : P.Sheets) :
    P'.mark (τ h x) = f * P.mark x * e⁻¹ := by
  rw [h.2.2 x (τ h x) (fun a => by erw [τ, Cover.mapFiberOf_apply]; rfl)]
  group

lemma mirror_entry [DecidableEq Z]
    (hp : Vertex.Mirror σ e f P P') (hq : Vertex.Mirror σ e g Q Q')
    (D M : ℕ) (i j : Fin D) (a b : Z) :
    Polynomial.map σ.toAlgHom.toRingHom (trip P Q D M (i,a) (j,b)) =
      trip P' Q' D M (i,g a) (j,f b) := by
  ext n
  rw [Polynomial.coeff_map]
  by_cases hn : n ≤ M
  · rw [trip_coeff _ _ _ _ hn, trip_coeff _ _ _ _ hn, mix_apply, mix_apply,
      map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    refine Fintype.sum_equiv (τ hp) _ _ fun x => ?_
    rw [map_sum]
    refine Fintype.sum_equiv (τ hq) _ _ fun y => ?_
    rw [map_mul, map_curl hp hq, mark hp, mark hq, relabel_entry]
    simp [Equiv.pmat_apply]
  · replace hn := Nat.lt_of_not_le hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((trip_degree ..).trans_lt hn),
        Polynomial.coeff_eq_zero_of_natDegree_lt ((trip_degree ..).trans_lt hn), map_zero]

lemma mirror [DecidableEq Z]
    (hp : Vertex.Mirror σ e f P P') (hq : Vertex.Mirror σ e g Q Q')
    (D M : ℕ) :
    Matrix.reindex (Equiv.prodCongr (.refl _) g) (Equiv.prodCongr (.refl _) f)
      ((trip P Q D M).map (Polynomial.map σ.toAlgHom.toRingHom)) =
        trip P' Q' D M := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  simpa using mirror_entry hp hq D M i j (g.symm a) (f.symm b)

end Build
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
