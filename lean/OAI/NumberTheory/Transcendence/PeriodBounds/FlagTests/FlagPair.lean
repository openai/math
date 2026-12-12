module

public import Mathlib.LinearAlgebra.Basis.Basic
import OAI.NumberTheory.Transcendence.Deep.Frob.LiftExchange

/-!
# Two flags

A common adapted basis exists for two filtrations, specified here
by arbitrary (linearly ordered) weights in two given bases.
This is ordinary finite-dimensional linear algebra over any field.

Proof by simultaneous maximality. Assign attainable grades to
the vectors of a basis; maximize pointwise (both flags). Suppose
a given step isn't spanned by the vectors getting that grade or above.
Find a nonzero vector there supported entirely on the "low" vectors;
that's an improvement via basis exchange, picking a pivot minimal for
the *other* grading on this support.

For related prior arguments and credits see e.g. FlagInterpolation.Pin and
TwoPins on low-height double adaptation over the rationals.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Dyad

open Module
variable {ι K V D : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder D]

def flag (b : Basis ι K V) (d : ι → D) (p : D) :=
  Submodule.span K (b '' {i | p ≤ d i})

lemma attains (b : Basis ι K V) (d : ι → D) (i : ι) : b i ∈ flag b d (d i) :=
  b.self_mem_span_image.mpr le_rfl

lemma anti (b : Basis ι K V) (d : ι → D) : Antitone (flag b d) :=
  fun _ _ le => Submodule.span_mono (Set.image_mono (fun _ h => le.trans h))

/-- Attainment of the given grades (from among given weights). -/
private def At (F : D → Submodule K V) (b : Basis ι K V) (d : ι → D) :=
  ∀ i, b i ∈ F (d i)

private lemma le {F : D → Submodule K V} {b : Basis ι K V} {d : ι → D}
    (hf : Antitone F) (h : At F b d) : flag b d ≤ F := by
  intro p
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact hf hi (h i)

private lemma full {a b : Basis ι K V} {d e : ι → D} {g : ι → ι}
    {F : D → Submodule K V}
    (hf : Antitone F)
    (ha : At (flag a d) b (d ∘ g)) (hb : At F b e)
    (hm : ∀ b' g', At (flag a d) b' (d ∘ g') → At F b' e →
      d ∘ g ≤ d ∘ g' → d ∘ g' ≤ d ∘ g) :
    flag b (d ∘ g) = flag a d := by
  classical
  have low := le (anti ..) ha
  have low' := le hf hb
  refine le_antisymm low (le (anti ..) ?_)
  intro i
  let W := Submodule.span K (b '' {j | d i ≤ (d ∘ g) j}ᶜ)
  have total : flag b (d ∘ g) (d i) ⊔ W = ⊤ := by
    unfold flag W
    rw [← Submodule.span_union, ← Set.image_union, Set.union_compl_self, Set.image_univ, b.span_eq]
  suffices z : W ⊓ flag a d (d i) = ⊥ by
    have e := sup_inf_assoc_of_le W (low (d i))
    rw [total, top_inf_eq, z, sup_bot_eq] at e
    rw [← e]
    exact attains a d i
  by_contra z
  obtain ⟨x,⟨out,p⟩,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  obtain ⟨j,hj,k⟩ := Finset.exists_min_image (b.repr x).support e
    (by simpa [Finset.nonempty_iff_ne_empty])
  have m : x ∈ F (e j) := low' (e j) (b.mem_span_image.mpr k)
  have t : ¬ d i ≤ d (g j) := b.mem_span_image.mp out hj
  obtain ⟨b',r,s⟩ := b.exists_exchange j x (isUnit_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))
  have := hm b' (Function.update g j i)
    (by
      intro l
      rcases eq_or_ne l j with rfl | h
      · simpa [r]
      · simpa [s l h,h] using ha l)
    (by
      intro l
      rcases eq_or_ne l j with rfl | h
      · simpa [r]
      · simpa [s l h] using hb l)
    (by
      intro l
      rcases eq_or_ne l j with rfl | h
      · simpa using le_of_not_ge t
      · simp [h]) j
  exact t (by simpa using this)

lemma common [Finite ι] (a c : Basis ι K V) (d e : ι → D) :
    ∃ b : Basis ι K V, ∃ u v : ι → D, flag b u = flag a d ∧ flag b v = flag c e := by
  classical
  let S : Set ((ι → ι) × (ι → ι)) := {p | ∃ b : Basis ι K V,
    At (flag a d) b (d ∘ p.1) ∧ At (flag c e) b (e ∘ p.2)}
  have ne : S.Nonempty := by
    cases isEmpty_or_nonempty ι
    · exact ⟨(id,id), a, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
    let := Fintype.ofFinite ι
    obtain ⟨j,-,l⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
    refine ⟨(id,fun _ => j), a, attains a d, fun _ => c.mem_span_image.mpr
      (fun _ _ => l _ (Finset.mem_univ _))⟩
  obtain ⟨⟨g,h⟩,⟨b,p,q⟩,max⟩ := S.toFinite.exists_maximalFor
    (fun p => (d ∘ p.1,e ∘ p.2)) S ne
  refine ⟨b,d ∘ g,e ∘ h,full (anti ..) p q ?_,full (anti ..) q p ?_⟩
  · intro b' g' p' q' l
    exact (max (show (g',h) ∈ S from ⟨b',p',q'⟩) ⟨l,le_rfl⟩).1
  · intro b' h' q' p' l
    exact (max (show (g,h') ∈ S from ⟨b',p',q'⟩) ⟨le_rfl,l⟩).2

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Dyad
