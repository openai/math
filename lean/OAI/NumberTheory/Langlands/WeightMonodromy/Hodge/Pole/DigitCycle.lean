module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Cleaning
import OAI.ArithmeticGeometry.Langlands.FF.B.WittMaps
import OAI.NumberTheory.Langlands.Witt.Laurent.DigitTerm
import OAI.NumberTheory.Langlands.Witt.Laurent.Carry

/-!
# Cleaning a cyclic approximation

Work with bounded Laurent-Witt approximants on [s,sp] containing 1.
If their gluing errors are deep at s then, up to this depth, digits
belong to the tilt unit ball. Higher digits contribute little at 1.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands

open FF _root_.OAI.NumberTheory.Langlands.Witt Sen.CC

variable {p : ℕ} [Fact p.Prime]

public abbrev BVec (p : ℕ) [Fact p.Prime] := Bounded p (Flat p)

variable {w : Grade}

lemma exists_max (z : Fin w.h → BVec p) (k : ℤ) :
    ∃ i j, j ≤ k ∧ ∀ a t, t ≤ k → ‖(z a).digit t‖ ≤ ‖(z i).digit j‖ := by
  choose f hf using fun i => (z i).eventually_digit_zero
  obtain ⟨c,hc⟩ := (Set.finite_range f).exists_ge
  have hm : k ∈ Finset.Icc (min c k) k := Finset.mem_Icc.mpr ⟨min_le_right ..,le_rfl⟩
  obtain ⟨⟨i,j⟩,hij,h⟩ := Finset.exists_max_image
    (Finset.univ ×ˢ Finset.Icc (min c k) k)
    (fun a => ‖(z a.1).digit a.2‖)
    ⟨(0,k), Finset.mem_product.mpr ⟨Finset.mem_univ _,hm⟩⟩
  refine ⟨i,j,(Finset.mem_Icc.mp (Finset.mem_product.mp hij).2).2,fun a t ht => ?_⟩
  rcases lt_or_ge t c with htc | htc
  · rw [hf a t (htc.trans_le (hc _ ⟨a,rfl⟩)), norm_zero]
    exact norm_nonneg _
  · exact h (a,t) (Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨(min_le_left ..).trans htc,ht⟩⟩)

variable [Theory] [WittData]

public abbrev onBand (b : Band p) : BVec p →ₐ[ℚ_[p]] b.R :=
  B.ofBounded p _ (fun h => h)

variable {b : Band p} {H : ℝ}

lemma digit_step {x y : BVec p} {d : ℕ}
    (h : Deep p (b.phi (onBand b x) -
      (p : b.S)^d * b.res (onBand b y)) H)
    (j : ℤ) (hj : 1 ≤ ‖x.digit j‖) :
    pRad p j * ‖x.digit j‖ ≤ pRad p H ∨
      ∃ k ≤ j, ‖x.digit j‖ ^ p ≤ ‖y.digit k‖ := by
  let τ : BVec p →ₐ[ℚ_[p]] b.S := B.ofBounded p _ (fun h => h)
  obtain ⟨u,e,hu⟩ : ∃ u, b.phi (onBand b x) = τ u ∧ u.digit j = x.digit j ^ p := by
    refine ⟨_, B.phi_ofBounded x, ?_⟩
    erw [Bounded.digit_transport]
    simp [frobenius_def]
  have ey : b.res (onBand b y) = τ y := B.res_ofBounded y
  let v := p^d * y
  have hg : (u-v).gauss b.s ≤ pRad p H := by
    erw [e, ey, ← map_natCast τ p, ← map_pow, ← map_mul, ← map_sub,
      Deep, B.norm_circle, B.gauss_ofBounded (Region.mem_circle.mpr rfl)] at h
    exact h
  obtain ⟨k,hk,hj'⟩ := Laurent.exists_digit_add_le (u-v).toLaurent v.toLaurent j
  rw [← map_add, sub_add_cancel, Bounded.digit_toLaurent, hu, norm_pow, le_max_iff] at hj'
  rcases hj' with ha | ha
  · left
    refine le_trans ?_ ((Bounded.weight_le_gauss b.pos _ k).trans hg)
    rw [Bounded.weight, ← pRad_int]
    refine mul_le_mul (pRad_le_pRad.mpr (by exact_mod_cast hk)) ?_
      (norm_nonneg _) (pRad_nonneg ..)
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) ha b.pos.le)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_comm]
    exact Real.self_le_rpow_of_one_le hj b.gt.le
  · right
    refine ⟨k-d,by omega,?_⟩
    simpa only [v, map_mul, map_pow, map_natCast, ← Laurent.pz_natCast,
      Laurent.digit_pz_mul, Bounded.digit_toLaurent] using ha

variable (z : Fin w.h → BVec p)
  (hz : ∀ i, Deep p (b.phi (onBand b (z i)) -
    (p : b.S)^w.step i * b.res (onBand b (z (w.next i)))) H)

include hz

lemma digit_bound (i) (k : ℤ) (h : 1 < ‖(z i).digit k‖) :
    pRad p k * ‖(z i).digit k‖ ≤ pRad p H := by
  obtain ⟨a,j,hj,hm⟩ := exists_max z k
  have hm1 := h.trans_le (hm i k le_rfl)
  rcases digit_step (hz a) j hm1.le with hd | ⟨l,hl,hd⟩
  · exact le_trans (mul_le_mul (pRad_le_pRad.mpr (by exact_mod_cast hj)) (hm i k le_rfl)
      (norm_nonneg _) (pRad_nonneg ..)) hd
  · exfalso
    exact (lt_self_pow₀ hm1 (Fact.out : p.Prime).one_lt).not_ge
      (hd.trans (hm _ _ (hl.trans hj)))

public lemma clean_cycle :
    ∃ y : LInt p,
      (∀ j : ℤ, (y.digit j).val = if (j : ℝ) < H then (z 0).digit j else 0) ∧
      Deep p (b.center (onBand b (z 0)) - restrict .unit (liftInt y)) H := by
  let f (j : ℤ) := if (j : ℝ) < H then (z 0).digit j else 0
  have hf (j) : ‖f j‖ ≤ 1 := by
    unfold f
    split
    · rename_i hj
      by_contra! hn
      exact (pRad_lt_pRad.mpr hj).not_ge ((le_mul_of_one_le_right (pRad_nonneg ..) hn.le).trans
        (digit_bound z hz 0 j hn))
    · simp
  obtain ⟨k,hk⟩ := (z 0).eventually_digit_zero
  obtain ⟨y,hy⟩ := Laurent.exists_digit (p := p)
    (fun j => (⟨_,hf j⟩ : unitBall (Flat p)))
    ⟨k,fun j hj => Subtype.ext (show f j = 0 by simp [f, hk j hj])⟩
  refine ⟨y, fun j => by rw [hy], ?_⟩
  erw [Deep, B.norm_unit, Band.center, onBand, B.res_ofBounded,
    restrict, liftInt, B.res_ofLaurent,
    ← B.ofBounded_of (h := fun h => h), ← map_sub, B.gauss_ofBounded (by simp)]
  apply Bounded.gauss_le
  intro i
  have mask (j : ℤ) :
      (Bounded.of y).toLaurent.digit j =
        if (j : ℝ) < H then (z 0).toLaurent.digit j else 0 := by
    rw [Bounded.digit_toLaurent, Bounded.digit_of, hy]
    rfl
  rw [Bounded.weight, Real.rpow_one, ← pRad_int, ← Bounded.digit_toLaurent, map_sub,
    Laurent.digit_sub_mask _ mask]
  split
  · rw [norm_zero, mul_zero]
    exact pRad_nonneg ..
  · rename_i hi
    rw [Bounded.digit_toLaurent]
    rcases le_or_gt ‖(z 0).digit i‖ 1 with h | h
    · exact (mul_le_of_le_one_right (pRad_nonneg ..) h).trans
        (pRad_le_pRad.mpr (not_lt.mp hi))
    · exact digit_bound z hz 0 i h

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
