module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtDolbeault
public import OAI.NumberTheory.Transcendence.Geo.Analytic.WirtingerPrimitive

/-! # Minus contraction and Cartan identity

Algebraic ingredients for solving ∂̄ by induction on variables.

-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

open Module Wirtinger OAI.NumberTheory.Transcendence.Analytic
open scoped QuickTower

namespace Ext

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [FiniteDimensional ℝ E] {p q : ℤ}

/-- Contraction by the (0,1) part of a tangent vector. -/
@[expose] def insMinus (v : E) : Ext E →ₗ[ℂ] Ext E :=
  contractCov ((cVec v).comp minus)

lemma insMinus_ι_mul (v : E) (ℓ : Cov E) (a : Ext E) :
    insMinus v (ι ℓ * a) = minus ℓ v • a - ι ℓ * insMinus v a := by
  simp [insMinus, contractCov_ι_mul]

@[simp] lemma insMinus_insMinus (v : E) (a : Ext E) : insMinus v (insMinus v a) = 0 :=
  contractCov_contractCov ..

lemma insMinus_comm (v w : E) (a : Ext E) :
    insMinus v (insMinus w a) = -insMinus w (insMinus v a) :=
  contractCov_comm ..

/- Use a semiconjugacy for twisting. -/
private lemma twist_map (c d : ℂ) :
    twist (E:=E) c d = map (c • plus + d • minus) := by
  ext; simp [twist_ι]

lemma insMinus_twist (c d : ℂ) (v : E) (a : Ext E) :
    insMinus v (twist c d a) = d • twist c d (insMinus v a) := by
  rw [insMinus, twist_map, contractCov_map,
    show ((cVec v).comp minus).comp (c • plus + d • minus) =
      d • ((cVec v).comp minus) by ext; simp, map_smul,
      LinearMap.smul_apply, map_smul]

lemma HasType.insMinus {a : Ext E} (h : a.HasType p q) (v : E) :
    (insMinus v a).HasType p (q-1) := by
  constructor
  · rw [← add_sub_assoc]
    exact h.deg.contractCov _
  · rw [HasHDeg, ← one_smul ℂ (Ext.twist 2 1 _), ← insMinus_twist, h.hdeg, map_smul]

omit [NormedSpace ℂ E] in
lemma evalCov_zero_of_contract {n : ℕ} (z : Fin n → CVec E)
    (i : Fin n) {a : Ext E} (h : contractCov (z i) a = 0) :
    evalCov z a = 0 := by
  induction n generalizing a with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [evalCov_succ]
    cases i using Fin.cases with
    | zero => rw [h, map_zero]
    | succ i =>
      apply ih _ i
      simpa [h] using contractCov_comm (z i.succ) (z 0) a

variable {J : Type*}


lemma HasType.eq_zero_of_insMinus [LinearOrder J] (b : Basis J ℂ E) {a : Ext E}
    (h : a.HasType p q) (hq : 0 < q) (hi : ∀ j, Ext.insMinus (b j) a = 0) :
    a = 0 := by
  refine (dzBasis b).ext_elem fun s => ?_
  rw [map_zero, Finsupp.zero_apply]
  by_contra hn
  rw [(h.of_repr_ne b hn).2, count, Nat.cast_pos, Finset.card_pos] at hq
  obtain ⟨k,hk⟩ := hq
  obtain ⟨hs,hk⟩ := Finset.mem_filter.mp hk
  obtain ⟨⟨j,r⟩,rfl⟩ := toLex.surjective k
  simp at hk; subst r
  obtain ⟨i,he⟩ : toLex (j,true) ∈ Set.range (s.orderEmbOfFin rfl) := by
    simpa using hs
  apply hn
  rw [dzBasis, repr_eq_evalCov _ _ rfl]
  apply evalCov_zero_of_contract _ i
  rw [he, show (Cov.dzBasis b).coord (toLex (j,true)) =
    (cVec (b j)).comp minus by ext; simp [Cov.repr_dzBasis_true]]
  exact hi j

variable {f : E → Ext E} {x v : E}

lemma insMinus_dbar (hf : DifferentiableAt ℝ f x) (v : E) :
    insMinus v (dbar f x) = dm v f x - dbar (fun y => insMinus v (f y)) x := by
  let b := complexFinBasis E
  simp only [dbar_eq b, map_sum, insMinus_ι_mul, Finset.sum_sub_distrib,
    minus_fderiv_post_linear _ hf]
  congr 1
  rw [dm]
  conv_rhs => rw [← b.sum_repr v, map_sum]
  simp [Cov.minus_bar, Cov.dz_apply]


lemma insMinus_dbar_eq (hf : DifferentiableAt ℝ f x)
    (hz : ∀ᶠ y in 𝓝 x, insMinus v (f y) = 0) :
    insMinus v (dbar f x) = dm v f x := by
  rw [insMinus_dbar hf, dbar_congr (η:=fun _ => 0) hz, dbar_const, sub_zero]

lemma dm_insMinus (hf : DifferentiableAt ℝ f x) (v w : E) :
    dm w (fun y => insMinus v (f y)) x = insMinus v (dm w f x) :=
  minus_fderiv_post_linear (insMinus v) hf _

lemma hasType_primitive (R : ℝ) (h : ∀ z : ℂ, ContDiffAt ℝ ∞ f (x + z • v))
    (ht : ∀ z : ℂ, (f (x + z • v)).HasType p q) :
    (primitive v R f x).HasType p q := by
  let L := (biproj (E:=E) p q - LinearMap.id).toContinuousLinearMap
  have hz : ∀ z : ℂ, L (f (x + z • v)) = 0 :=
    fun z => sub_eq_zero.mpr (ht z).biproj_self
  exact biproj_eq_self_iff.mp (sub_eq_zero.mp (primitive_killed h R L hz))

lemma insMinus_primitive_eq_zero (R : ℝ) (h : ∀ z : ℂ, ContDiffAt ℝ ∞ f (x + z • v))
    {w : E} (hz : ∀ z : ℂ, insMinus w (f (x + z • v)) = 0) :
    insMinus w (primitive v R f x) = 0 :=
  primitive_killed h R (insMinus w).toContinuousLinearMap hz

end Ext
end OAI.NumberTheory.Transcendence.Analytic
