module
public import OAI.NumberTheory.ShaAV.MX.RI.Matrix

/-!
# Local joint nonsingularity

Over a nonarchimedean valuation ring, given two surjective integral
matrices `A`, `B` of the same shape, find a right inverse `Z` of `A`
such that `B * Z` has unit determinant.

To do this we find common columns `W` giving unit determinants for
both matrices and normalize. Two proper subspaces do not cover the
residue space; we implement this idea directly with column updates.
-/

namespace SAV.MX.RI

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Matrix

variable {ι κ : Type} {w : World} [Mist.Ultra w.v]

public lemma lt_add {x y : ℂ} (hx : w.v x < 1) (hy : w.v y < 1) : w.v (x + y) < 1 :=
  (Mist.Ultra.na _ _).trans_lt (max_lt hx hy)

public lemma le_sub {x y : ℂ} (hx : w.v x ≤ 1) (hy : w.v y ≤ 1) : w.v (x - y) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (Mist.Ultra.na _ _).trans (max_le hx (by simpa using hy))

namespace IntAt

omit [Mist.Ultra w.v] in
private lemma update [DecidableEq ι] {W : Matrix κ ι ℂ} (hW : IntAt w W)
    (i : ι) {c : κ → ℂ} (hc : ∀ k, w.v (c k) ≤ 1) :
    IntAt w (W.updateCol i c) := by
  intro k j
  rw [updateCol_apply]
  split
  · exact hc k
  · exact hW k j

variable [DecidableEq ι] [Fintype ι] {M : Matrix ι ι ℂ}

public lemma det (h : IntAt w M) : w.v M.det ≤ 1 := by
  rw [det_apply']
  apply le_trans (w.v_sum _ _ zero_le_one ?_)
  · rw [w.loss_ultra, one_mul]
  intro σ _
  have hp : w.v (∏ i, M (σ i) i) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ w.v.nonneg _) (fun i _ ↦ h (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simpa [hs] using hp

private lemma adjugate (h : IntAt w M) : IntAt w M.adjugate := by
  intro i j
  rw [adjugate_apply]
  apply det
  intro k l
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  · simp
  · simp
  · exact h _ _

private lemma inv (h : IntAt w M) (hd : w.v M.det = 1) : IntAt w M⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact h.adjugate.smul (by rw [map_inv₀, hd, inv_one])

end IntAt

private lemma avoid {f g : (κ → ℂ) → ℂ} {x y : κ → ℂ}
    (hx : ∀ k, w.v (x k) ≤ 1) (hy : ∀ k, w.v (y k) ≤ 1)
    (hfx : 1 ≤ w.v (f x)) (hgy : 1 ≤ w.v (g y))
    (hf : f (x+y) = f x + f y) (hg : g (x+y) = g x + g y) :
    ∃ c, (∀ k, w.v (c k) ≤ 1) ∧ 1 ≤ w.v (f c) ∧ 1 ≤ w.v (g c) := by
  rcases le_or_gt 1 (w.v (g x)) with hgx|hgx
  · exact ⟨x,hx,hfx,hgx⟩
  rcases le_or_gt 1 (w.v (f y)) with hfy|hfy
  · exact ⟨y,hy,hfy,hgy⟩
  have aux {a b : ℂ} (ha : 1 ≤ w.v a) (hb : w.v b < 1) : 1 ≤ w.v (a+b) := by
    by_contra! hh
    have : w.v (a+b + -b) < 1 := lt_add hh (by simpa using hb)
    simp only [add_neg_cancel_right] at this
    exact ha.not_gt this
  refine ⟨x+y,fun k ↦ (Mist.Ultra.na _ _).trans (max_le (hx k) (hy k)),?_,?_⟩
  · rw [hf]; exact aux hfx hfy
  · rw [hg, add_comm]; exact aux hgy hgx

variable [DecidableEq ι] [Fintype ι] [Fintype κ] {A B : Matrix ι κ ℂ}

private def Pass (w : World) (A : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) : Prop :=
  IntAt w W ∧ 1 ≤ w.v (A * W).det

omit [Mist.Ultra w.v] in
private lemma start (h : HasRI (fun x ↦ w.v x ≤ 1) A) : ∃ W, Pass w A W := by
  obtain ⟨W,hW,h⟩ := h
  exact ⟨W,h,by rw [hW, det_one, map_one]⟩

private lemma joint_aux
    (ha : HasRI (fun x ↦ w.v x ≤ 1) A) (hb : HasRI (fun x ↦ w.v x ≤ 1) B)
    (s : Finset ι) :
    ∃ X Y, Pass w A X ∧ Pass w B Y ∧ ∀ i ∈ s, ∀ k, X k i = Y k i := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨X,hX⟩ := start ha
    obtain ⟨Y,hY⟩ := start hb
    exact ⟨X,Y,hX,hY,by simp⟩
  | insert i s _ ih =>
    obtain ⟨X,Y,⟨hX,hx⟩,⟨hY,hy⟩,he⟩ := ih
    let f c := (A * X.updateCol i c).det
    let g c := (B * Y.updateCol i c).det
    have hfx : 1 ≤ w.v (f (X · i)) := by unfold f; rwa [updateCol_eq_self]
    have hgy : 1 ≤ w.v (g (Y · i)) := by unfold g; rwa [updateCol_eq_self]
    have lin (A : Matrix ι κ ℂ) (X : Matrix κ ι ℂ) (x y) :
        (A * X.updateCol i (x+y)).det =
          (A * X.updateCol i x).det + (A * X.updateCol i y).det := by
      simp only [mul_updateCol, mulVec_add, det_updateCol_add]
    obtain ⟨c,hc,hf,hg⟩ := avoid (f := f) (g := g)
      (fun k ↦ hX k i) (fun k ↦ hY k i) hfx hgy (lin ..) (lin ..)
    refine ⟨X.updateCol i c, Y.updateCol i c, ⟨hX.update i hc,hf⟩, ⟨hY.update i hc,hg⟩,?_⟩
    intro j hj k
    by_cases h : j = i
    · simp [h]
    · rw [updateCol_ne h, updateCol_ne h]
      exact he j ((Finset.mem_insert.mp hj).resolve_left h) k

public lemma joint_local (ha : HasRI (fun x ↦ w.v x ≤ 1) A) (hi : IntAt w A)
    (hb : HasRI (fun x ↦ w.v x ≤ 1) B) :
    ∃ Z, IntAt w Z ∧ A * Z = 1 ∧ 1 ≤ w.v (B * Z).det := by
  obtain ⟨X,Y,⟨hX,hx⟩,⟨_,hy⟩,he⟩ := joint_aux ha hb Finset.univ
  have : X = Y := Matrix.ext fun k i ↦ he i (Finset.mem_univ _) k
  subst Y
  have hd := (hi.mul hX).det.antisymm hx
  refine ⟨X * (A * X)⁻¹,hX.mul ((hi.mul hX).inv hd),?_,?_⟩
  · rw [← Matrix.mul_assoc, mul_nonsing_inv]
    refine isUnit_iff_ne_zero.mpr fun h ↦ ?_
    rw [h, map_zero] at hd
    exact zero_ne_one hd
  · rw [← Matrix.mul_assoc, det_mul, det_nonsing_inv, Ring.inverse_eq_inv,
      map_mul, map_inv₀, hd, inv_one, mul_one]
    exact hy

end SAV.MX.RI
