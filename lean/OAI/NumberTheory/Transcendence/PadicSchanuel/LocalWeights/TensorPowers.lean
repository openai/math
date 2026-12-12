module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixLaws
import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.GaussianWidth

/-!
# Tensor-power bounds for matrix kernels

A tensor-power estimate bounds the price of contracting against a
matrix kernel for a nonarchimedean absolute value. Over a field with
an embedding of ℂ, this recovers the bound from the complex layout
and its tensor-power certificate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat UltrametricAbsoluteValue
open Filter Topology
open scoped Classical Matrix

variable {X Y F : Type} [Field F]

lemma TensorSupplyBound.hom [Finite X] {L : Layout Plane X} {x : X → F}
    {a} (h : TensorSupplyBound L x a) {E : Type} [Field E] {H : Type*}
    [FunLike H F E] [RingHomClass H F E] (f : H) :
    TensorSupplyBound L (f ∘ x) a := by
  obtain ⟨s,hs,hL,p,I,_,z,W,h,rfl,hw⟩ := h
  refine ⟨s,hs,hL,p,I,inferInstance,fun i => f ∘ z i,W,h,by ext; simp,
    fun i => ⟨(hw i).1,?_⟩⟩
  rw [← show f ∘ (W i).tensor F = (W i).tensor E from by ext; simp [Wires.tensor,wire]]
  exact (hw i).2.hom f

lemma TensorSupplyBound.of_short [Finite X] {L : Layout Plane X} {x} {p r} (h : ShortSupply L x p r)
    (hr : 0 ≤ r) {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) :
    TensorSupplyBound L x (p + width s * r) := by
  obtain ⟨I,_,z,c,h,rfl⟩ := h
  choose W hw using h
  refine ⟨s,hs,hL,p,I,inferInstance,z,W,add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (PeriodRelations.TensorCost.width_nonneg s)),rfl,hw⟩
  rcases isEmpty_or_nonempty I with he | hn
  · simpa [bits] using hr
  · exact (bits_le_iff ..).mpr c

namespace NonarchimedeanPrice
variable {t : ℝ} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

section
variable [UltrametricAbsoluteValue F] (P : NonarchimedeanPrice F t)

lemma batch_upper {L : Layout Plane X} {x} {a} (h : TensorSupplyBound L x a) :
    P.ρ L x ≤ 2 ^ a * vectorSupNorm x ^ t := by
  obtain ⟨s,hs,hL,p,I,_,z,W,h,r,hw⟩ := h
  obtain ⟨i,hi⟩ := hs
  let N := Layout.atom i Unit
  let M : Matrix X Unit F := Matrix.of fun i _ => x i
  have b : TensorSupplyBound (L.prod N) (vec M) a :=
    ⟨s,⟨_,hi⟩,(L.supp_prod _).trans (Set.union_subset hL
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hi))),
      p,I,inferInstance,fun j => z j ∘ Prod.fst,W,h,
      by ext; simp [vec,M,r],
      fun j => ⟨(hw j).1,(hw j).2.trans (Layout.res_pull _ (L.local_fst N))⟩⟩
  have bound := P.batch b 1
  rw [show M *ᵥ 1 = x by ext; simp [M,Matrix.mulVec,dotProduct], P.unit, mul_one] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (matrixMaxNorm_nonneg _) (EntrywiseNormBound.col x).le P.tpos.le) (by positivity))

variable {H : Type*} [FunLike H ℂ F] [RingHomClass H ℂ F]

lemma upper_hom {L : Layout Plane X} {x} {a} (h : TP L x a) (f : H) :
    P.ρ L (f ∘ x) ≤ 2 ^ a * vectorSupNorm (f ∘ x) ^ t := by
  let s := insert 0 L.finite_supp.toFinset
  have cs : Continuous (fun ε : ℝ => 2 ^ (a + ε + width s * ε) * vectorSupNorm (f ∘ x) ^ t) := by
    fun_prop (disch := norm_num)
  rw [show a = a + 0 + width s * 0 by ring]
  refine ge_of_tendsto (cs.continuousWithinAt (s := Set.Ioi 0) (x := 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  obtain ⟨n,hn,g⟩ := ((eventually_gt_atTop 0).and (h ε he)).exists
  refine le_of_pow_le_pow_left₀ hn.ne' (by
    have := vectorSupNorm_nonneg (f ∘ x)
    positivity) ?_
  rw [mul_pow, Profile.pow_rpow_comm (vectorSupNorm_nonneg _), ← vectorSupNorm_tpow, ← P.pow,
      ← Real.rpow_mul_natCast (by positivity), add_mul, mul_assoc (width s),
      show tpow (f ∘ x) n = f ∘ tpow x n by ext; simp [tpow]]
  have sup : L.supp ⊆ s := by intro i hi; simp [s,hi]
  exact P.batch_upper ((TensorSupplyBound.of_short g (by positivity) (Finset.insert_nonempty ..)
    ((L.supp_pow n).trans sup)).hom f)

lemma kernel_hom {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y ℂ} {a b : ℝ}
    (h : TP (LX.prod LY) (vec M) a) (f : H) (hop : EntrywiseNormBound (M.map f) b) (y) :
    P.ρ LX (M.map f *ᵥ y) ≤ 2 ^ a * b ^ t * P.ρ LY y :=
  (P.contract ..).trans (mul_le_mul_of_nonneg_right
    ((P.upper_hom h f).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (vectorSupNorm_nonneg _) hop.le P.tpos.le) (by positivity)))
    (P.nonneg ..))

end
variable [UltrametricAbsoluteValue ℂ] (P : NonarchimedeanPrice ℂ t)

lemma upper {L : Layout Plane X} {x} {a : ℝ} (h : TP L x a) :
    P.ρ L x ≤ 2 ^ a * vectorSupNorm x ^ t :=
  P.upper_hom h (RingHom.id ℂ)

lemma kernel {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y ℂ} {a b : ℝ}
    (h : TP (LX.prod LY) (vec M) a) (hop : EntrywiseNormBound M b) (y) :
    P.ρ LX (M *ᵥ y) ≤ 2 ^ a * b ^ t * P.ρ LY y :=
  P.kernel_hom h (RingHom.id ℂ) hop y

lemma mask_tp {A : Type} [Finite A] [Nonempty A] {L : Layout Plane A}
    {m : A → ℂ} {a b} (h : TP L m a) (hb : ∀ i, ν (m i) ≤ b) (x) :
    P.ρ L (fun i => m i * x i) ≤ 2 ^ a * b ^ t * P.ρ L x := by
  cases nonempty_fintype A
  rw [show (fun i => m i * x i) = Matrix.diagonal m *ᵥ x by ext; simp [Matrix.mulVec_diagonal]]
  refine P.kernel ?_ (EntrywiseNormBound.diagonal m ((ν.nonneg _).trans (hb (Classical.arbitrary A))) hb) x
  have p := Layout.pure_eq (K := ℂ) (L.local_fst L) (L.local_snd L)
  rw [← add_zero a]
  apply ((h.pull (L.local_fst L)).mul p.tp).congr
  simp [vec, Matrix.diagonal_apply]

end NonarchimedeanPrice

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
