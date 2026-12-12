module

public import OAI.NumberTheory.Transcendence.Shared.QbarEmbedding
public import OAI.NumberTheory.Transcendence.Arith.Place.Infinity
import OAI.NumberTheory.Transcendence.Eff.ExternalDefs

/-!
# Archimedean embeddings over ℚ(i)

For a number field K containing a specified square root `i` of -1,
work with embeddings sending it to the standard square root of -1.
Every absolute value above infinity is accounted for.

This file provides notation for the embeddings of K obtained when
composing with embeddings of qbar, to index the archimedean places of
(possibly varying) extensions while leaving them implicit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.RootI
open NumberField

lemma I_mem_qbar : Complex.I ∈ qbar :=
  Effective.I_mem_qbar

def QI : qbar := ⟨Complex.I, I_mem_qbar⟩

@[simp] lemma coe_QI : (QI : ℂ) = Complex.I := rfl
lemma QI_sq : QI ^ 2 = -1 := Subtype.ext Complex.I_sq

/-- Orientation condition on a qbar embedding. -/
def Good (σ : qbar →+* ℂ) : Prop := σ QI = Complex.I

@[simp] lemma good_algebraMap : Good (algebraMap qbar ℂ) := rfl

lemma good_conj {σ : qbar →+* ℂ} (h : ¬ Good σ) :
    Good ((starRingEnd ℂ).comp σ) := by
  have he : σ QI ^ 2 = Complex.I ^ 2 := by rw [← map_pow, QI_sq, map_neg, map_one, Complex.I_sq]
  have he' := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left h
  unfold Good
  simp [he']

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  (i : RootI K) (v : InfinitePlace K)

/-- Oriented embedding, valued in qbar. -/
def embedQ : K →+* qbar := qbarEmbeddingEquiv K (i.embedding v)

@[simp] lemma coe_embedQ (x) : (i.embedQ v x : ℂ) = i.embedding v x := rfl

@[simp] lemma embedQ_val : i.embedQ v i.val = QI := Subtype.ext (i.embedding_val v)

/-- The place given by composing the embedding at v with a qbar embedding. -/
def move (σ : qbar →+* ℂ) : InfinitePlace K :=
  .mk (σ.comp (i.embedQ v))

@[simp] lemma move_algebraMap : i.move v (algebraMap qbar ℂ) = v :=
  i.mk_embedding v

lemma move_apply (σ : qbar →+* ℂ) (x : K) :
    i.move v σ x = ‖σ (i.embedQ v x)‖ := rfl

lemma embedding_move {σ : qbar →+* ℂ} (h : Good σ) :
    i.embedding (i.move v σ) = σ.comp (i.embedQ v) :=
  i.embedding_mk _ (by rw [RingHom.comp_apply, embedQ_val]; exact h)

lemma embedding_move_apply {σ : qbar →+* ℂ} (h : Good σ) (x : K) :
    i.embedding (i.move v σ) x = σ (i.embedQ v x) :=
  RingHom.congr_fun (i.embedding_move v h) x

lemma exists_move (w : InfinitePlace K) :
    ∃ σ : qbar →+* ℂ, Good σ ∧ i.move v σ = w := by
  obtain ⟨σ, h⟩ := exists_embedding_comp K (i.embedQ v) (i.embedding w)
  refine ⟨σ, ?_, by rw [move, h, mk_embedding]⟩
  simpa [Good] using RingHom.congr_fun h i.val

lemma embedQ_comap (f : K →+* L) (w : InfinitePlace L) :
    i.embedQ (w.comap f) = ((i.map f).embedQ w).comp f :=
  RingHom.ext fun _ => Subtype.ext (RingHom.congr_fun (i.embedding_comap f w) _)

lemma move_comap (f : K →+* L) (w : InfinitePlace L) (σ : qbar →+* ℂ) :
    i.move (w.comap f) σ = ((i.map f).move w σ).comap f := by
  rw [move, embedQ_comap, move, InfinitePlace.comap_mk]
  rfl

end OAI.NumberTheory.Transcendence.Arith.RootI
