module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Act
public import OAI.NumberTheory.Langlands.EN.TensPi
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.JointHeat
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.SplitTest
import OAI.NumberTheory.Langlands.Pivot
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles

/-!
# Tensor rules for activation

Readouts for the joint direction respect external tensors, message
padding and nominal auxiliary extensions.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Lab EN _root_.Filter

variable {K : LabelKit} {H : Geo K}

namespace EN

variable {ι : Type*} [Fintype ι] {A : ι → Lab K} {L : Lab K}

/-- Product direction. -/
@[expose] def IsTensPiDir (p : Parts L A) (ξ : ∀ i, Tits (State H (A i)))
    (ζ : Tits (State H L)) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → ζ.ray 0 t = tensPi p (fun i => (ξ i).ray 0 t)

variable {p : Parts L A} {ξ : ∀ i, Tits (State H (A i))} {ζ : Tits (State H L)}

lemma IsTensPiDir.speed (h : IsTensPiDir p ξ ζ) :
    dist ζ 0 ^ 2 = ∑ i, dist (ξ i) 0 ^ 2 := by
  have d := dist_tensPi p (fun i => (ξ i).ray 0 1) (fun _ => 0)
  simpa only [← h zero_le_one, tensPi_zero, Tits.dist_ray_base _ _ zero_le_one, one_mul] using d


lemma IsTensPiDir.busemann (h : IsTensPiDir p ξ ζ) (x : ∀ i, State H (A i)) :
    ζ.busemann 0 (tensPi p x) = ∑ i, (ξ i).busemann 0 (x i) := by
  rw [← neg_inj, ← Finset.sum_neg_distrib]
  apply tendsto_nhds_unique (ζ.tendsto_neg_busemann _)
  apply (tendsto_finsetSum _ (fun i _ => (ξ i).tendsto_neg_busemann (x i))).congr'
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [h ht, pairing_tensPi]
  simp only [div_eq_mul_inv, Finset.sum_mul]

lemma IsTensPiDir.ray (h : IsTensPiDir p ξ ζ) (x : ∀ i, State H (A i)) (t : ℝ) :
    ζ.ray (tensPi p x) t = tensPi p (fun i => (ξ i).ray (x i) t) := by
  rcases le_total t 0 with ht|ht
  · simp only [Tits.ray_nonpos _ _ ht]
  refine (Tits.eq_ray ζ _ _ ht ?_ ?_).symm
  · apply le_of_sq_le_sq _ (by positivity)
    rw [dist_comm, dist_tensPi, mul_pow, h.speed, Finset.mul_sum]
    simp only [Tits.dist_ray_base _ _ ht, mul_pow]
    exact le_rfl
  · rw [← ζ.busemann_sub 0, h.busemann, h.busemann, h.speed]
    simp only [Tits.busemann_ray' _ _ _ ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith

end EN

namespace LatticeModifications.Compression

variable {A N M : Lab K}


section Pi
variable {ι : Type*} [Fintype ι] {a n m : ι → Lab K}
    (p : Parts A a) (q : Parts N n) (r : Parts M m)
    (x : ∀ i, State H (((a i).prod (n i)).prod (m i)))

lemma joint_pi (H : Geo K) : IsTensPiDir ((p.prod q).prod r)
    (fun i => joint H (a i) (n i) (m i)) (joint ..) := by
  intro t ht
  simp only [joint_spec _ _ _ _ ht]
  rw [tensPi_prod, tensPi_prod, tensPi_zero, tensPi_anchor, tensPi_anchor]

lemma deficit_pi (T : ℝ) :
    deficit T (tensPi ((p.prod q).prod r) x) = ∑ i, deficit T (x i) := by
  simp only [deficit, (joint_pi p q r H).busemann, rate_parts H q, Finset.sum_sub_distrib,
    Finset.mul_sum]

lemma extract_pi [Split H] (T : ℝ) :
    extract T (tensPi ((p.prod q).prod r) x) = tensPi r (fun i => extract T (x i)) := by
  rw [extract, (joint_pi p q r H).ray, split_tensPi]
  rfl
end Pi


variable {A' N' M' P Q : Lab K}
variable (T : ℝ) (x : State H ((A.prod N).prod M))

lemma joint_pull (e : Gate M M') :
    let y := push ((Gate.refl _).prod e) x
    extract T y = push e (extract T x) ∧ deficit T y = deficit T x := by
  have h : SendsDir ((Gate.refl _).prod e) (joint H A N M) (joint ..) := by
    intro t ht
    rw [joint_spec _ _ _ _ ht, joint_spec _ _ _ _ ht, push_prod, push_refl, push_zero]
  simp only [extract, deficit, ← h.ray, split_push_prod, h.busemann, and_self]

lemma joint_append [Split H] (b : State H P) :
    let y := push (.assoc ..) (x ⊗ₑ b)
    extract T y = extract T x ⊗ₑ b ∧ deficit T y = deficit T x := by
  have h : SendsDir (.assoc _ _ P) (tensDir (joint H A N M) 0) (joint ..) := by
    intro t ht
    rw [tensDir_zero_ray _ _ ht, joint_spec _ _ _ _ ht, joint_spec _ _ _ _ ht, Tits.zero_ray]
    simp [push_assoc]
  simp only [extract, deficit, ← h.ray, tensDir_ray, Tits.zero_ray,
    (splitRetraction_split H).append_snd, h.busemann, busemann_tensDir,
    Tits.zero_busemann, add_zero, and_self]


lemma joint_grow [Split H] (ea : Gate A' (A.prod P)) (en : Gate N' (N.prod Q))
    (y : State H ((A'.prod N').prod M))
    (tile_y : tile id y =
      tile (fun r => (((ea r.1.1).1, (en r.1.2).1), r.2)) x *
      tile (fun r => (ea r.1.1).2) (0 : State H P) *
      tile (fun r => (en r.1.2).2) (anchor H Q T)) :
    extract T y = extract T x ∧ deficit T y = deficit T x ∧ reduced T y = reduced T x := by
  let e := (Gate.shuffle A N P Q).trans (ea.symm.prod en.symm)
  let g := (Gate.swap23 _ M _).trans (e.prod (.refl M))
  let θ := tensDir (thermalDir H P 1) (thermalDir H Q (-1))
  have hy : y = push g (x ⊗ₑ (0 ⊗ₑ anchor H Q T)) := by
    rw [← tile_id_eq, tile_y, tile_push, tile_tens, tile_tens, mul_assoc]
    rfl
  have h : SendsDir g (tensDir (joint ..) θ) (joint ..) := by
    intro t ht
    simp only [θ, g, e, tensDir_zero_ray _ _ ht, joint_spec _ _ _ _ ht,
      thermalDir_ray _ _ _ ht, mul_one, mul_neg_one, zero_warm, Gate.swap23, push_trans,
      push_swap, push_assoc_symm, push_prod, push_refl]

    rw [push_shuffle, ← anchor_prod, ← anchor_prod, push_prod, push_anchor, push_anchor]
  have d : deficit T y = deficit T x := by
    rw [deficit, deficit, hy, h.busemann, busemann_tensDir, busemann_tensDir, Tits.busemann_self,
      busemann_thermalDir, lon_anchor, rate_gate H en, rate_prod]
    ring
  refine ⟨?_, d, ?_⟩
  · rw [extract, extract, hy, ← h.ray, tensDir_ray, push_trans, split_push_prod,
      (splitRetraction_split H).append_fst]
    simp
  · rw [reduced, reduced, d, hy, dist_push_zero, dist_tens_zero_sq, dist_tens_zero_sq, dist_self,
      lon_push, lon_tens, lon_tens, lon_zero, lon_anchor]
    have : dist (anchor H Q T) 0 ^ 2 = T ^ 2 * rate H Q := by
      rw [anchor, dist_warm_sq, dist_self, lon_zero]; ring
    rw [this]; congr 1; ring

end LatticeModifications.Compression
end OAI.NumberTheory.Langlands
