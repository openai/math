module

public import OAI.NumberTheory.ShaFiniteness.Gauge.Tilt
public import OAI.NumberTheory.ShaFiniteness.Op.Block
public import OAI.NumberTheory.ShaFiniteness.Op.Perm

/-!
# Permuting equal-size buckets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Pas

variable {S A : Obj.{0}} {k : ℕˢ} {N : ℕ} [NeZero N]

lemma bucket_perm (hk : std N ∣ k) (i j : Fin N) :
    ∃ σ : HPerm (HFin k), ∀ x, bucket N k x = std i ↔ bucket N k (σ x) = std j := by
  standardize with hk
  obtain ⟨σ,hσ⟩ := bucketStd_perm hk (Equiv.swap i j)
  exact ⟨σ, fun _ => by simp [hσ, ← Equiv.eq_symm_apply]⟩

namespace Op

variable {K G : Type} [Field K] [Group G] [HIdx S]

lemma perm_on [HIdx A] (p : HP S A) (σ : HPerm A) :
    ∃ π : HPerm S, inflate p (perm σ) = (perm π : Op S K G) := by
  standardize
  refine ⟨⟨fun x => p.put x (σ (p.get x)), fun x => p.put x (σ.symm (p.get x)),
    by intro; simp, by intro; simp⟩, ?_⟩
  apply Matrix.ext
  intro x y
  have : p.Fiber x y ∧ p.get x = σ (p.get y) ↔ x = p.put y (σ (p.get y)) :=
    ⟨by rintro ⟨h,k⟩; rw [← k]; exact Eq.symm h.symm,
     by intro h; rw [h]; exact ⟨(p.fiber_put ..).symm, by simp⟩⟩
  simp [Port.infM, Port.vary, ← ite_and, this]

lemma perm_bucket (p : HP S (HFin k)) (hk : std N ∣ k) (i j : Fin N) :
    let b := icomp (bucket N k) (hpGet p)
    ∃ π : HPerm S, (perm π : Op S K G) * block b i = block b j * perm π ∧
      ∃ f, inflate p f = (perm π : Op S K G) := by
  obtain ⟨σ,h⟩ := bucket_perm hk i j
  have e : (perm σ : Op (HFin k) K G) * block (bucket N k) i =
      block (bucket N k) j * perm σ := by
    apply perm_mask
    standardize with h
    exact h
  obtain ⟨π,hπ⟩ := perm_on (K := K) (G := G) p σ
  refine ⟨π, ?_, perm σ, hπ⟩
  simpa only [inflate_mul, inflate_block, hπ] using congrArg (inflate p) e

end Op
end OAI.NumberTheory.ShaFiniteness
