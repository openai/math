module

public import OAI.NumberTheory.Langlands.LocalWD.P.Model
public import OAI.NumberTheory.Langlands.LocalWD.Comparison.Transport.FrameMap
public import OAI.NumberTheory.Langlands.LocalWD.Comparison.Aligned
public import OAI.NumberTheory.Langlands.GeoTate
public import OAI.NumberTheory.Langlands.LocalWeil.MapDegree
import OAI.NumberTheory.Langlands.StOps
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.WDTate

/-!
# Semistable comparison compatibility
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWD.P

open Analysis.Langlands ArithmeticGeometry.Langlands

open Topology Filter Module
open scoped TensorProduct

set_option autoImplicit false

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {K : Type}
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {j : ClosureHom ℚ_[p] K}

variable [PeriodRingFacts]

abbrev C (hj : Isometry j.base) := comparison j (rigid hj)

theorem change {j' : ClosureHom ℚ_[p] K} (hj : Isometry j.base) (hj' : Isometry j'.base)
    {X D} (h : (C hj).HasFrame X D) : (C hj').HasFrame X D := by
  obtain ⟨σ,hσ⟩ := j'.exists_auto j (ringHom_eq_of_rat_dense (Padic.denseRange_ratCast p)
    _ _ hj'.continuous hj.continuous)
  have ht g : galois p σ * galois p (j.galMap g) = galois p (j'.galMap g) * galois p σ := by
    rw [← hσ, ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply, ← map_mul,
      ← map_mul, mul_assoc, mul_inv_cancel_left]
  refine Comparison.Transport.id ?_ h
  exact {
    ψ := (galois p σ).toAlgHom.toRingHom
    alg x := (galois p σ).commutes x
    j := id
    small := tendsto_id
    τ _ := rfl
    π _ := rfl
    t g x := DFunLike.congr_fun (ht g) x
    s w x := by
      have hs : gal p σ * ws j w = ws j' w * gal p σ := by
        change ∀ g, gal p σ * gal p (j.galMap g) = gal p (j'.galMap g) * gal p σ at ht
        rw [ws, ws, ← mul_assoc, ht, mul_assoc,
          ← ((commute σ).zpow_left _).eq, mul_assoc]
      exact DFunLike.congr_fun hs x
    d x := (d_gal σ x).symm }

theorem transport (hj : Isometry j.base) (σ : Gp p) :
    Nonempty ((C hj).Transport (C hj) σ.toAlgHom.toRingHom) := by
  let ψ := Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id ℚ_[p] (BSt p))
  have hm a x : ψ (a ⊗ₜ[ℚ_[p]] x) = σ a ⊗ₜ[ℚ_[p]] x := rfl
  refine ⟨{ ψ := ψ.toRingHom
            alg a := hm a 1
            j := id
            small := tendsto_id
            τ _ := rfl
            π _ := rfl
            t g x := ?_
            s w x := ?_
            d x := ?_ }⟩
  · change ψ (gal p _ x) = gal p _ (ψ x)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul => simp only [gal_tmul, hm, id_eq]
  · change ψ (ws j w x) = ws j w (ψ x)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul => simp only [ws, AlgEquiv.mul_apply, phi_zpow_tmul, gal_tmul, hm]
  · change ψ (d p x) = d p (ψ x)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul => simp only [d_tmul, hm]

open LocalWeil

theorem aligned {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (hj : Isometry j.base) {f : ClosureHom K L} (hf : Isometry f.base)
    (hfj : Isometry (f.comp j).base) :
    Nonempty ((C hj).Aligned (C hfj) f.galMap.toMonoidHom
      (LocalWeil.map f hf.continuous).toMonoidHom) := by
  refine ⟨{
    π := toGalois_map _ _
    d := rfl
    s w := ?_
    u := f.galMap
    small := ?_
    τ _ := rfl
    t g := ?_ }⟩
  · let := normedAlgebraOfIsometry _ hf
    change (ws j (LocalWeil.map f hf.continuous w)).toAlgHom =
      (ws (f.comp j) w).toAlgHom
    rw [ws, ws, toGalois_map, adeg, deg_map, adeg, ClosureHom.comp_galMap_apply,
      ← absResDegree_mul K L, Nat.cast_mul, mul_comm _ (WeilDegree.deg w),
      mul_assoc, mul_comm _ (absResDegree K : ℤ)]
  · exact ((gal_open hf).map_nhds_eq f.galMap.continuous.continuousAt).trans
      (congrArg nhds (map_one _))
  · change _ = (gal p ((f.comp j).galMap g)).toAlgHom
    erw [ClosureHom.comp_galMap_apply]; rfl

open FRep WeilDegree

set_option backward.isDefEq.respectTransparency.types false in
private theorem seed (hj : Isometry j.base) :
    (C hj).HasFrame (tateLine K p (-1)) (WD.tate 1 (-1)) := by
  let b := Basis.singleton Unit (QpBar p)
  let t : A p := 1 ⊗ₜ[ℚ_[p]] BSt.t p
  have hu : IsUnit t := (BSt.isUnit_t p).map Algebra.TensorProduct.includeRight
  let i := algebraMap (QpBar p) (A p)
  let a := algebraMap ℚ_[p] (QpBar p)
  have hm (z : ℚ_[p]) : 1 ⊗ₜ[ℚ_[p]] (z • BSt.t p) = i (a z) * t := by
    rw [← Algebra.smul_def, TensorProduct.tmul_smul]
    exact (algebraMap_smul (QpBar p) z t).symm
  have m (f : End (QpBar p) (QpBar p)) :
      mat _ b b f () () = i (f 1) := by
    change i (LinearMap.toMatrix b b f () ()) = _
    simp [b, LinearMap.toMatrix_apply]
  have mg (g : AbsGal K) :
      mat (A p) b b ((tateLine K p (-1)).ρ g) () () * gal p (j.galMap g) t = t := by
    rw [m, gal_tmul, BSt.smul_t, cycloQ_galMap, hm, ← mul_assoc, ← map_mul]
    change i (((cycloPow K p (-1) g) * 1) * _) * _ = _
    rw [mul_one, cycloPowOver_apply', zpow_neg_one,
      inv_mul_cancel₀ ((map_ne_zero a).mpr (cycloQ_ne_zero p g)), map_one, one_mul]
  have mp (w : LocalWeil K) : (phi p ^ (-adeg w)) t =
      i (((q (LocalWeil K) : QpBar p) ^ deg w) ^ (-1 : ℤ)) * t := by
    have hq : q (LocalWeil K) = p ^ absResDegree K := by
      change resCard K = _
      simpa [prime_eq hj] using resCard_eq_resChar_pow K
    rw [phi_zpow_tmul, BSt.phi_zpow_t, hm, map_zpow₀, map_natCast, zpow_neg,
      adeg, mul_comm (deg w), zpow_mul, zpow_natCast, hq, Nat.cast_pow, zpow_neg_one]
  refine ⟨{
    m := Unit, n := Unit, b := b, c := b
    Y := Matrix.of fun _ _ => t
    inv := ⟨Matrix.of fun _ _ => ↑(hu.unit⁻¹), ?_, ?_⟩
    smooth := Eventually.of_forall fun g => Matrix.ext fun | (), () => ?_
    weil w := Matrix.ext fun | (), () => ?_
    mono := ?_ }⟩
  · ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply]
  · ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply]
  · rw [Matrix.mul_apply, Fintype.sum_unique]
    exact mg g
  · simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.map_apply, Matrix.of_apply]
    change _ * ws j w t = t * _
    rw [ws, AlgEquiv.mul_apply, mp, map_mul, AlgEquiv.commutes, mul_comm (i _),
      ← mul_assoc]
    congr 1
    · exact mg (toGalois K w)
    · symm
      let X : FRep (QpBar p) (LocalWeil K) := 1
      refine (m ((X.tateWeil (-1)).ρ w)).trans (congrArg i ?_)
      refine (X.tateWeil_apply (-1) w (1 : QpBar p)).trans ?_
      change _ * 1 = _
      rw [mul_one]
  · rw [show (WD.tate 1 (-1) : WD (QpBar p) (LocalWeil K)).N = 0 by rfl, map_zero,
      Matrix.mul_zero]
    ext ⟨⟩ ⟨⟩
    change d p t = 0
    rw [d_tmul, BSt.t, BSt.N_cris, TensorProduct.tmul_zero]

theorem line (hj : Isometry j.base) (a : ℤ) :
    (C hj).HasFrame (tateLine K p a) (WD.tate 1 a) := by
  let P (a : ℤ) := (C hj).HasFrame (tateLine K p a) (WD.tate 1 a)
  have add {a b} (h : P a) (k : P b) : P (a+b) :=
    (Comparison.HasFrame.tensor h k).congr (tateLine_tensor ..)
      (by rw [WD.tensor_tate_tate]; exact (WD.tensor_one _).tate _)
  have neg {a} (h : P a) : P (-a) :=
    (Comparison.HasFrame.dual h).congr (dual_tateLine ..)
      (by rw [WD.dual_tate]; exact WD.dual_one.tate _)
  induction a using Int.induction_on with
  | zero =>
    rw [tateLine_zero, WD.tate_zero]
    exact Comparison.HasFrame.one _ (toGalois K).toMonoidHom rfl
  | succ n h => exact add h (neg (seed hj))
  | pred n h => exact add h (seed hj)

end OAI.NumberTheory.Langlands.LocalWD.P
