module

public import OAI.NumberTheory.Langlands.Law.Word
public import OAI.NumberTheory.Langlands.Law.Blocks
public import OAI.NumberTheory.Langlands.Law.Dyadic

/-!
# Dyadic exchange-displacement estimate

Abstract formulation in terms of a displacement function on permutations,
with the quadrilateral bound for commuting involutions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open Real Equiv

structure Disp (I : Type*) where
  d : Perm I → ℝ
  nonneg : ∀ u, 0 ≤ d u
  symm : ∀ u, d u.symm = d u
  tri : ∀ u v, d (u.trans v) ≤ d u + d v
  quad : ∀ u v : Perm I, u.symm = u → v.symm = v → u.trans v = v.trans u →
    d (u.trans v)^2 ≤ d u^2 + d v^2

namespace Disp

theorem conj {I : Type*} (D : Disp I) (u v w : Perm I)
    (h : u.trans v = w.trans u) :
    D.d v ≤ D.d w + 2 * D.d u := by
  have h' := D.tri u.symm (w.trans u)
  rw [D.symm] at h'
  have h'' : u.symm.trans (w.trans u) = v := by rw [← h]; ext; simp
  rw [h''] at h'
  linarith only [h', D.tri w u]

open Word

variable {ι α : Type*} [Fintype ι] {n : ℕ} (b : Blocks ι n)
  (D : Disp ((ι → α) × (ι → α)))

theorem exchange_le {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j, j < n →
      D.d (prodCongr (perm α (b.step j)) (perm α (b.step j))) ≤ B * (j+1)) :
    D.d (prodComm _ _) ≤ √(2 ^ n) * (D.d (Word.flip α {b.start}) + 32 * B) := by
  rw [← flip_univ, ← b.end_eq, ← b.begin_eq, show 32 * B = 16 * (2 * B) by ring]
  apply dyadic_le n (fun j => D.d (Word.flip α (b.part j))) (by positivity)
  intro j hj
  let s := b.part j
  let t := s.map (b.step j).toEmbedding
  let u := Word.flip α s
  let v := Word.flip α t
  rw [b.double _ hj, flip_disjUnion]
  change D.d (u.trans v) ≤ √2 * (D.d u + _)
  let r := D.d u + 2 * B * (j+1)
  have hu : D.d u ≤ r := le_add_of_nonneg_right (by positivity)
  have hr : 0 ≤ r := (D.nonneg _).trans hu
  have hv : D.d v ≤ r := by
    apply le_trans (D.conj _ v u (flip_map s (b.step j)))
    dsimp [r]
    linarith only [h j hj]
  have he : u.trans v = v.trans u := by
    have hst : Disjoint s t := b.disjoint j hj
    unfold u v
    rw [← flip_disjUnion _ _ hst, ← flip_disjUnion _ _ hst.symm, Finset.disjUnion_comm]
  change _ ≤ √2 * r
  rw [← sq_le_sq₀ (D.nonneg _) (by positivity), mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), two_mul]
  exact (D.quad u v rfl rfl he).trans
    (add_le_add (pow_le_pow_left₀ (D.nonneg _) hu _) (pow_le_pow_left₀ (D.nonneg _) hv _))

end Disp
end OAI.NumberTheory.Langlands.Law

