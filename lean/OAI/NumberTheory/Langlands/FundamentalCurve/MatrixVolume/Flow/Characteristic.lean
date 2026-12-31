module

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Flow.Transport
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Length
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Slope

/-! Characteristic curves. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


namespace Flow
open Discrete
variable {S : Type} (F : Flow A a V ι κ S)


variable [Fintype κ] [DecidableEq κ]

private def move (H : Sq n (ι ⊕ κ)) (C : Sq n κ) (r : ℝ) :=
  H - cols H * (r • inverse (interpolate C r)) * (cols H)ᴴ

variable {H : Sq n (ι ⊕ κ)} {C : Sq n κ} {r : ℝ} (he : tail H = C-1)

private lemma resolvent (hp : Pos (interpolate C r)) :
    1 - r • inverse (interpolate C r) * (C-1) = inverse (interpolate C r) := by
  have hh : r • (C-1) = interpolate C r - 1 := by simp [interpolate_eq]
  rw [Matrix.smul_mul, ← Matrix.mul_smul, hh, Matrix.mul_sub, hp.inverse_mul, Matrix.mul_one]
  abel

include he in
private lemma move_cols (h : Herm A H) (hp : Pos (interpolate C r)) :
    cols (move H C r) = cols H * inverse (interpolate C r) := by
  let Y := r • inverse (interpolate C r)
  have hm : cols (move H C r) = cols H - cols H * Y * tail H := by
    ext i j : 1
    simp [cols,move,Y,tail,mul_apply,h.1.apply]
  rw [hm, he, Matrix.mul_assoc]
  conv_lhs => lhs; rw [← Matrix.mul_one (cols H)]
  rw [← Matrix.mul_sub, resolvent hp]

include he in
private lemma move_tail (h : Herm A H) (hp : Pos (interpolate C r)) :
    tail (move H C r) = (C-1) * inverse (interpolate C r) := by
  nth_rw 1 [← he]
  exact congrArg (fun Y => Matrix.submatrix Y Sum.inr id) (move_cols he h hp)

variable [Fintype ι]

omit [Fintype ι] in
private lemma resolvent_deriv (hp : Pos (interpolate C r)) :
    HasDerivAt (fun t => t • inverse (interpolate C t))
      (inverse (interpolate C r) * inverse (interpolate C r)) r := by
  have hd := hasDerivAt_inverse hp.flat.isUnit (hasDerivAt_interpolate C r)
  convert! (hasDerivAt_id' r).smul hd using 1
  let Y := inverse (interpolate C r)
  rw [one_smul,smul_neg, ← Matrix.smul_mul, ← Matrix.smul_mul]
  have h := congrArg (· * Y) (resolvent hp)
  rw [Matrix.sub_mul, Matrix.one_mul] at h
  simpa [sub_eq_add_neg,add_comm,Y] using h.symm

private def sandwich (X : Rect n ι κ) : Sq n κ →L[ℝ] Sq n ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun D => X * D * Xᴴ
      map_add' := by simp [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by simp }

include he in
private lemma move_deriv (h : Herm A H) (hp : Pos (interpolate C r)) :
    HasDerivAt (move H C) (-vel (move H C r)) r := by
  rw [vel,move_cols he h hp,conjTranspose_mul,hp.inverse.hermitian.eq,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (inverse _) (inverse _)]
  have hd := (sandwich (cols H)).hasFDerivAt.comp_hasDerivAt _ (resolvent_deriv hp)
  exact hd.const_sub H

open Classical in
private def lift (A : StarSubalgebra ℝ (Mat n)) (H : Sq n (ι ⊕ κ)) (C : Sq n κ) (r : ℝ) :
    space A (ι ⊕ κ) :=
  if h : Herm A (move H C r) then h.vec else 0

omit [DecidableEq κ] [Fintype ι] in
private lemma val_lift (h : Herm A H) (hc : Herm A C)
    (hp : Pos (interpolate C r)) :
    (lift A H C r).val = move H C r := by
  have hm : Herm A (move H C r) :=
    h.sub (((hp.herm_inverse (hc.interpolate r)).smul r).sandwich
      (show Over A (cols H) from fun _ _ => h.over ..))
  simp [lift,hm]

include he in
private lemma lift_deriv (h : Herm A H) (hc : Herm A C)
    {t x : ℝ} (hp : Pos (interpolate C (t-x))) :
    HasDerivAt (fun s => (lift A H C (t-s)).val) (vel (lift A H C (t-x)).val) x := by
  have hd : HasDerivAt (fun s => (lift A H C s).val) (-vel (move H C (t-x))) (t-x) := by
    refine (move_deriv he h hp).congr_of_eventuallyEq ?_
    filter_upwards [(hasDerivAt_interpolate C (t-x)).continuousAt.eventually (pos_near hp)]
      with s hs
    exact val_lift h hc (hs (hc.interpolate s).1)
  rw [val_lift h hc hp]
  have hs : HasDerivAt (fun s => t-s) (-1) x := (hasDerivAt_id' _).const_sub t
  simpa using! hd.scomp x hs

include he in
private lemma characteristic (h : Herm A H) (hc : Herm A C) (hp : Pos C)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    F.f (h.vec,t) = factor a (interpolate C t) * F.f (lift A H C t,0) := by
  let X := fun s => lift A H C (t-s)
  let b := fun s => factor a (interpolate C (t-s))
  have hts {s} (hs : s ∈ Icc (0:ℝ) t) : t-s ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hs.2,(sub_le_self _ hs.1).trans ht.2⟩
  have hb {s} (hs : s ∈ Icc (0:ℝ) t) : HasDerivAt b (-(rate a C (t-s)*b s)) s := by
    have hs' : HasDerivAt (fun x => t-x) (-1) s := (hasDerivAt_id' _).const_sub t
    simpa [b] using! (hasDerivAt_factor_interpolate hp a (hts hs)).comp s hs'
  have hx {s} (hs : s ∈ Icc (0:ℝ) t) :
      HasDerivAt (fun s => (X s).val) (vel (X s).val) s :=
    lift_deriv he h hc (hp.interpolate (hts hs))
  have hz : b t * F.f (X t,t) = b 0 * F.f (X 0,0) := by
    refine ends_eq ht.1 (g := fun s => b s * F.f (X s,s)) ?_ ?_
    · intro s hs
      have cx : ContinuousAt X s := tendsto_subtype_rng.mpr (hx hs).continuousAt
      exact ((hb hs).continuousAt.mul ((F.lip.continuous.tendsto _).comp
        (cx.prodMk_nhds tendsto_id))).continuousWithinAt
    · intro s hs
      have hs' := Ioo_subset_Icc_self hs
      have hd := F.transport ⟨hs.1,hs.2.trans_le ht.2⟩ (hx hs')
      have hr : a * tr (tail (X s).val) = rate a C (t-s) := by
        have hp' := hp.interpolate (hts hs')
        rw [show (X s).val = _ from val_lift h hc hp', move_tail he h hp']
        rfl
      rw [hr] at hd
      convert! (hb hs').mul hd using 1
      ring
  have h0 : lift A H C 0 = h.vec := by
    apply Subtype.ext
    rw [val_lift h hc (by rw [interpolate_zero]; exact Pos.one)]
    simp [move]
  have hone : factor a (1 : Sq n κ) = 1 := by
    simp [factor,determinant_eq,flat_one]
  simpa [X,b,h0,hone] using hz

theorem evaluate {B : Rect n ι κ} (h : Herm A (attach D B (C-1))) (hp : Pos C)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ G : space A (ι ⊕ κ),
      G.val.submatrix Sum.inl Sum.inl = D - t • (B * inverse (interpolate C t) * Bᴴ) ∧
      F.f (h.vec,t) = factor a (interpolate C t) * F.f (G,0) := by
  have hc' : Herm A (C-1) := h.submatrix Sum.inr
  have hc : Herm A C := by simpa using hc'.add Herm.one
  refine ⟨_,?_,F.characteristic rfl h hc hp ht⟩
  rw [val_lift h hc (hp.interpolate ht), ← Matrix.smul_mul, ← Matrix.mul_smul]
  rfl

theorem evaluate_one {B : Rect n ι κ} (h : Herm A (attach D B (C-1))) (hp : Pos C) :
    ∃ G : space A (ι ⊕ κ), G.val.submatrix Sum.inl Sum.inl = schur D B C ∧
      F.f (h.vec,1) = factor a C * F.f (G,0) := by
  simpa [schur] using F.evaluate h hp (right_mem_Icc.mpr zero_le_one)

end Flow
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
