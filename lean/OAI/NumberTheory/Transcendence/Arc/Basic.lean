module

public import OAI.NumberTheory.Transcendence.Arc.Defs
public import OAI.NumberTheory.Transcendence.Shared.QbarEmbedding

/-!
# Basic API for arcs

In particular a bound for embeddings of the bare arithmetic gate, by testing
on the trivial representation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix Groups MatrixApprox
open scoped MvPolynomialNorm

@[simp] lemma emb_one : emb 1 = algebraMap qbar ℂ := rfl

@[simp] lemma emb_galOfEmbedding (σ : qbar →+* ℂ) : emb (galOfEmbedding σ) = σ := rfl

@[simp] lemma galOfEmbedding_emb (σ : GQ) : galOfEmbedding (emb σ) = σ :=
  galOfEmbedding.apply_symm_apply _

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {J : Type} [Fintype J] [DecidableEq J]
variable {t t' : Transition ι} {h h' : Hol ι}
variable {k c c' n a d m : ℕ} [NeZero n]

omit [Fintype J] in
@[simp] lemma run_one {R : Type} [CommRing R] (g : GL ι R) :
    run (1 : Poly ι J) g = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

lemma test_one (grade : ι → ℕ) (hc : (Fintype.card J : ℝ) ≤ Real.exp d) :
    Test grade d (1 : Poly ι J) where
  degree := by simp only [one_apply]; intros; split <;> simp
  norm i j := by
    rw [one_apply]
    split
    · simp
    · simpa using Real.exp_nonneg d
  card := hc
  one := run_one _
  mul := by simp

lemma sandwich_one {l : ℕ} (h h' : Hol ι)
    (F : Matrix (Sheet ι n × Fin m) (Sheet ι n × Fin l) qbar) :
    sandwich (1 : Poly ι J) h h' F = onSides J F := by
  simp [sandwich, onLast_one]

theorem Realization.small (r : Realization t h h' k c n a m)
    (ha : 2 ≤ a) (hm : (n * a)^c ≤ m) (σ : GQ) (hσ : t.valid σ) :
    MatSmall (c * m) (r.F.map (emb σ)) := by
  have htest : Test t.grade 1 (1 : Poly ι Unit) :=
    test_one _ (by simp)
  obtain ⟨_, _, hs, _⟩ := r.model σ le_rfl (by rwa [mul_one]) htest hσ ha le_rfl
  rw [sandwich_one] at hs
  intro ⟨u,b⟩ ⟨u',b'⟩
  simpa only [map_apply, onSides_apply, ite_true] using hs ((u, ()), b) ((u', ()), b')

end OAI.NumberTheory.Transcendence.Arc
