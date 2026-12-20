module
public import OAI.NumberTheory.ShaAV.MX.RI.Joint

/-!
# Specialize one entry while keeping determinants nonzero locally

We have many determinants, affine-linear in each entry of a
variable matrix, and a separate local witness for each. Prescribe
a value for one entry so that specializing all the witnesses in
that entry to that value (or anything in its residue class)
preserves all the successes. This works because there is at most
one forbidden residue per determinant.
-/

namespace SAV.MX.RI

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Matrix

variable {w : World} [Mist.Ultra w.v]

private lemma lt_diff {x y : ℂ} (hx : w.v x < 1) (hy : w.v y < 1) : w.v (x-y) < 1 := by
  rw [sub_eq_add_neg]
  exact lt_add hx (by simpa using hy)

private lemma affine_bad {D : ℂ → ℂ} {z : ℂ}
    (hz : w.v z ≤ 1) (hd : 1 ≤ w.v (D z))
    (ha : ∃ a, ∀ x, D x = D z + (x-z)*a)
    {x y : ℂ} (hx : w.v x ≤ 1) (hx' : w.v (D x) < 1) (hy' : w.v (D y) < 1) :
    w.v (x-y) < 1 := by
  obtain ⟨a,h⟩ := ha
  have h1 : 1 ≤ w.v a := by
    by_contra! hs
    have hm : w.v ((x-z)*a) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_left (w.v.nonneg _) (le_sub hx hz)).trans_lt hs
    have hlt := lt_diff hx' hm
    rw [h x, add_sub_cancel_right] at hlt
    exact hd.not_gt hlt
  have hxy : D x - D y = (x-y)*a := by rw [h x, h y]; ring
  have hlt := lt_diff hx' hy'
  rw [hxy, map_mul] at hlt
  exact (le_mul_of_one_le_right (w.v.nonneg _) h1).trans_lt hlt

private lemma many {τ : Type} [Fintype τ] (s : Finset ℂ)
    (hcard : Fintype.card τ < s.card)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → w.v (x-y) = 1)
    (D : τ → ℂ → ℂ)
    (hw : ∀ t, ∃ z, w.v z ≤ 1 ∧ 1 ≤ w.v (D t z) ∧
      ∃ a, ∀ x, D t x = D t z + (x-z)*a) :
    ∃ r ∈ s, ∀ t x, w.v x ≤ 1 → w.v (x-r) < 1 → 1 ≤ w.v (D t x) := by
  by_contra! h
  choose t x hx hm hd using fun r : s ↦ h r r.property
  have inj : Function.Injective t := by
    intro r u e
    obtain ⟨z,hz,hg,ha⟩ := hw (t r)
    have hh := affine_bad hz hg ha (hx r) (hd r) (show w.v (D (t r) (x u)) < 1 by rw [e]; exact hd u)
    have he : (r:ℂ) - u = (x r - x u) - ((x r - r) - (x u - u)) := by ring
    have hlt : w.v ((r:ℂ) - u) < 1 := he ▸ lt_diff hh (lt_diff (hm r) (hm u))
    exact Subtype.ext (by_contra fun hne ↦ hlt.ne (hs _ r.property _ u.property hne))
  exact hcard.not_ge (by simpa using Fintype.card_le_of_injective t inj)

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- Change one entry. -/
@[expose] public def put (Z : Matrix κ ι ℂ) (k : κ) (i : ι) (x : ℂ) : Matrix κ ι ℂ :=
  Matrix.of fun k' i' ↦ if k' = k ∧ i' = i then x else Z k' i'

variable [Fintype ι] [Fintype κ]

private lemma det_put (T : Matrix ι ι ℂ) (H : Matrix ι κ ℂ) (Z : Matrix κ ι ℂ)
    (k : κ) (i : ι) :
    ∃ a, ∀ x, (T + H * put Z k i x).det =
      (T + H * Z).det + (x-Z k i) * a := by
  let M := T + H * Z
  refine ⟨(M.updateCol i (H · k)).det, fun x ↦ ?_⟩
  let d := x - Z k i
  have he : T + H * put Z k i x = M.updateCol i ((M · i) + d • (H · k)) := by
    ext r c
    rw [Matrix.add_apply, mul_apply]
    by_cases h : c = i
    · subst c
      rw [updateCol_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hu j : H r j * put Z k i x j i = H r j * Z j i + if j = k then d * H r k else 0 := by
        by_cases hj : j = k
        · subst j
          simp [put, d]
          ring
        · simp [put, hj]
      simp_rw [hu]
      simp [Finset.sum_add_distrib, M, mul_apply, add_assoc]
    · rw [updateCol_ne h]
      simp [M, mul_apply, put, h]
  rw [he, det_updateCol_add, updateCol_eq_self, det_updateCol_smul]

public lemma specialize_entry {τ : Type} [Fintype τ] (s : Finset ℂ)
    (hcard : Fintype.card τ < s.card)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → w.v (x-y) = 1)
    (T : τ → Matrix ι ι ℂ) (H : τ → Matrix ι κ ℂ) (Z : τ → Matrix κ ι ℂ)
    (h : ∀ t, IntAt w (Z t) ∧ 1 ≤ w.v (T t + H t * Z t).det)
    (k : κ) (i : ι) :
    ∃ r ∈ s, ∀ t x, w.v x ≤ 1 → w.v (x-r) < 1 →
      1 ≤ w.v (T t + H t * put (Z t) k i x).det := by
  apply many s hcard hs (fun t x ↦ (T t + H t * put (Z t) k i x).det)
  intro t
  have he : put (Z t) k i (Z t k i) = Z t := by
    ext l j
    simp +contextual [put]
  refine ⟨Z t k i,(h t).1 k i,?_⟩
  rw [he]
  exact ⟨(h t).2,det_put ..⟩

end SAV.MX.RI
