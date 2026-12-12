module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeExtend
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Pairing
import OAI.NumberTheory.Transcendence.Modularity.Aut.GDecomp
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.FD
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Admissibility and Petersson pairing on adelic forms
-/

@[expose] public section
noncomputable section

open CongruenceSubgroup UpperHalfPlane Filter Topology MeasureTheory
open scoped MatrixGroups ComplexConjugate ComplexOrder

namespace OAI.NumberTheory.Transcendence.Modularity.A

open GLAd MixedTate.Modular

theorem smooth_on_K {α : Type*} {f : GLAd → α} (h : IsLocallyConstant f) :
    ∀ᶠ g in 𝓝 (1 : GLAd), ∀ x ∈ K, f (x * g) = f x := by
  have ho : IsOpen {p : GLAd × GLAd | f (p.1 * p.2) = f p.1} :=
    (h.comp_continuous continuous_mul).prodMk (h.comp_continuous continuous_fst)
      {p | p.1 = p.2}
  obtain ⟨u,v,_,hv,hu,hv1,e⟩ := generalized_tube_lemma co_K.isCompact
    (isCompact_singleton (x := (1:GLAd))) ho (by rintro ⟨x,_⟩ ⟨-,rfl⟩; simp)
  filter_upwards [hv.mem_nhds (hv1 rfl)] with g hg x hx
  exact @e (x,g) ⟨hu hx,hg⟩

theorem smooth (k : ℕ) : (rep k).IsSmooth := fun v =>
  (smooth_on_K (form v).smooth).mono fun _ h => ext _ _ h

theorem adm (k : ℕ) : (rep k).IsAdm := by
  classical
  refine ⟨smooth k, fun H hH => ?_⟩
  obtain ⟨N,hN,h⟩ := Kp_basis.mem_iff.mp (hH.mem_nhds H.one_mem)
  have : NeZero N := ⟨hN⟩
  have : FiniteDimensional ℂ (CuspForm Γ(N) (k:ℤ)) := MixedTate.Elliptic.finiteDim_CuspForm _ _
  obtain ⟨s,hs,hcov⟩ := co_K.isCompact.elim_nhds_subcover
    (fun x => {y | x⁻¹ * y ∈ H}) (fun x _ =>
      (hH.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp))
  let L : (rep k).Fixed H →ₗ[ℂ] (s → CuspForm Γ(N) (k:ℤ)) :=
    { toFun := fun v x => ((form v.val).isGlobal x.val).bundle
        (principal v.val ((rep k).Fixed_anti h v.prop) _ (hs _ x.prop))
      map_add' := fun _ _ => funext fun _ => DFunLike.ext _ _ fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => DFunLike.ext _ _ fun _ => rfl }
  refine Module.Finite.of_injective L (fun v w e => Subtype.ext (ext _ _ (fun y hy => ?_)))
  obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp (hcov hy)
  rw [val_fixed _ v.prop hxy,val_fixed _ w.prop hxy]
  exact congrArg DFunLike.coe (congrFun e ⟨x,hx⟩)

structure Petersson (k : ℕ) (B : rep k →ₗ⋆[ℂ] rep k →ₗ[ℂ] ℂ) : Prop where
  definite (v : rep k) : v ≠ 0 → B v v ≠ 0
  translate (g : GLAd) (v w : rep k) :
    B ((rep k).ρ g v) ((rep k).ρ g w) = ((detAbs g).val : ℂ) ^ (2 - (k:ℤ)) * B v w
  level {N : ℕ} [NeZero N] {v w : rep k} :
    v ∈ (rep k).Fixed (K1 N) → w ∈ (rep k).Fixed (K1 N) →
      B v w = pairing k (v.val 1) (w.val 1)

variable {k : ℕ} (v w : rep k)

private def b (x : GLAd) : ℂ :=
  ((detAbs x).val : ℂ) ^ ((k:ℤ)-2) * pairing k (v.val x) (w.val x)

private theorem b_continuous : Continuous (b v w) := by
  have h := lc_detAbs.prodMk ((form v).smooth.prodMk (form w).smooth)
  exact (h.comp (fun p => (p.1.val : ℂ)^((k:ℤ)-2) * pairing k p.2.1 p.2.2)).continuous

private theorem b_ad (γ : GLQr) (x : GLAd) :
    b v w (GLQr.ad γ * x) = b v w x := by
  rw [b,b,(form v).slash,(form w).slash,pairing_slash
    ((form v).isGlobal _) ((form w).isGlobal _) (adj_pos γ.property),
    adj_det,map_mul,detAbs_ad,Units.val_mul,Units.val_inv_eq_inv_val,
    Rat.cast_mul,Rat.cast_inv,mul_zpow,inv_zpow,mul_comm _ ((↑(detAbs x).val : ℂ)^_),
    mul_assoc,inv_mul_cancel_left₀]
  exact zpow_ne_zero _ (by exact_mod_cast γ.val.det.ne_zero)

private theorem b_comm (x y : GLAd) : b v w (x * y) = b v w (y * x) := by
  let z := x * y / (y * x)
  have hz : z ∈ closure (Set.range GLQr.ad) := by
    simp [closure_ad,z,mul_comm (det x)]
  rw [show x*y = z*(y*x) from (div_mul_cancel ..).symm]
  refine isClosed_eq ((b_continuous v w).comp (continuous_id.mul continuous_const))
    continuous_const |>.closure_subset_iff.mpr ?_ hz
  rintro _ ⟨γ,rfl⟩; exact b_ad ..

private theorem b_K (x : K) : b v w x = pairing k (v.val x) (w.val x) := by
  simp [b,detAbs_K x.prop]

section
variable [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure]

private theorem integrable_b : Integrable (fun x : K => b v w x) μ :=
  ((b_continuous v w).comp continuous_subtype_val).integrable_of_hasCompactSupport
    (.of_compactSpace _)

private theorem definite_b (hne : v ≠ 0) :
    ∫ x : K, b v v x ∂μ ≠ 0 := by
  obtain ⟨x,hx⟩ : ∃ x : K, v.val x ≠ 0 := by
    by_contra! h; exact hne (ext _ _ (fun x hx => h ⟨x,hx⟩))
  have hpos (y : K) (hy : v.val y ≠ 0) : 0 < (b v v y).re := by
    rw [b_K]
    exact (Complex.pos_iff.mp (pairing_pos ((form v).isGlobal _) hy)).1
  suffices 0 < RCLike.re (∫ x : K, b v v x ∂μ) from fun e => this.ne' (by rw [e,map_zero])
  rw [← integral_re (integrable_b ..)]
  refine integral_pos_of_integrable_nonneg_nonzero
    (Complex.continuous_re.comp ((b_continuous v v).comp continuous_subtype_val))
    (integrable_b v v μ).re ?_ (hpos x hx).ne'
  intro y
  change 0 ≤ (b v v y).re
  by_cases hy : v.val y = 0
  · simp [b_K,hy]
  · exact (hpos y hy).le

private theorem translate_b (g : GLAd) :
    ∫ x : K, b ((rep k).ρ g v) ((rep k).ρ g w) x ∂μ =
      ((detAbs g).val : ℂ) ^ (2 - (k:ℤ)) * (∫ x : K, b v w x ∂μ) := by
  obtain ⟨γ,t,ht,e⟩ := exists_K1 1 g
  rw [K1_one] at ht
  let t' : K := ⟨t,ht⟩
  rw [← integral_mul_left_eq_self (fun x : K => b v w x) t', ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have eq : b v w (t' * x : K) = b v w (x.val * g) := by
    rw [b_comm,e,mul_assoc,b_ad]; rfl
  beta_reduce
  rw [eq,b_K,b,val_ρ,val_ρ,map_mul,detAbs_K x.prop,one_mul,
    ← neg_sub (k:ℤ) 2,zpow_neg,inv_mul_cancel_left₀]
  exact zpow_ne_zero _ (by exact_mod_cast (detAbs g).ne_zero)

omit [BorelSpace K] [μ.IsHaarMeasure] in
private theorem level_b [IsProbabilityMeasure μ] {N : ℕ} [NeZero N]
    (hv : v ∈ (rep k).Fixed (K1 N)) (hw : w ∈ (rep k).Fixed (K1 N)) :
    ∫ x : K, b v w x ∂μ = pairing k (v.val 1) (w.val 1) := by
  have e (x : GLAd) : b v w x = pairing k (v.val 1) (w.val 1) := by
    obtain ⟨γ,t,ht,rfl⟩ := exists_K1 N x
    have h : (1:GLAd)⁻¹ * t ∈ K1 N := by simpa
    rw [b_ad,b_K v w ⟨t,K1_le N ht⟩,val_fixed v hv h,val_fixed w hw h]
  simp [e]

end

theorem petersson_exists (k : ℕ) : ∃ B, Petersson k B := by
  borelize (↥K)
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have e (x : K) (f g : rep k) : b f g x = pairing k (ev k x f) (ev k x g) := b_K ..
  refine ⟨LinearMap.mk₂'ₛₗ _ _ (fun v w => ∫ x : K, b v w x ∂μ) ?_ ?_ ?_ ?_, {
    definite := fun v => definite_b v μ
    translate := fun g v w => translate_b v w μ g
    level := fun hv hw => level_b _ _ μ hv hw }⟩
  · intro v v' w
    rw [← integral_add (integrable_b ..) (integrable_b ..)]
    simp [e]
  · intro c v w
    simp [e, integral_const_mul]
  · intro v w w'
    rw [← integral_add (integrable_b ..) (integrable_b ..)]
    simp [e]
  · intro c v w
    simp [e, integral_const_mul]

end OAI.NumberTheory.Transcendence.Modularity.A
