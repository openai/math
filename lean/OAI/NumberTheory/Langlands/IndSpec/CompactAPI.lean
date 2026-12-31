module

public import OAI.NumberTheory.Langlands.IndSpec.ArchIndDefs
public import OAI.MeasureTheory.Langlands.HaarProb

/-!
# Compact-model interface

Basic properties bundled into `CompactSound`, to be proved for
the parabolic inductions we use.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.IndSpec

open MeasureTheory.Langlands

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace M] (s : IndSpec G P M)

/-- Properties of compact-model induction. -/
class CompactSound : Prop where
  compact : CompactSpace s.K
  factorization (g : G) : ∃ (p : P) (k : s.K), g = s.emb p * k
  half_pos (p : P) : 0 < s.half p
  kMean_shift {f : G → ℂ} (h : Continuous f)
    (ht : ∀ p x, f (s.emb p * x) = (s.half p : ℂ) ^ 2 * f x) (g : G) :
    s.kMean (fun x => f (x * g)) = s.kMean f
  compactModel (τ) : s.CompactModel τ (s.ind τ) (s.encode τ)
  encode_injective (τ) : Function.Injective (s.encode τ)
  ind_unitary {τ : HilbRep M} (h : τ.Unitary) : (s.ind τ).Unitary
  ind_isIso {τ τ' : HilbRep M} (h : τ.IsIso τ') : (s.ind τ).IsIso (s.ind τ')

export CompactSound (compact factorization half_pos kMean_shift compactModel
  encode_injective ind_unitary ind_isIso)


variable (τ : HilbRep M)

/-- Translation of continuous sections. -/
def shift [ContinuousMul G] : G →* Module.End ℂ (s.sections τ) where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.val (x * g),
        f.property.1.comp (continuous_id.mul continuous_const), fun p x => by
          dsimp only
          rw [mul_assoc, f.property.2]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f x
    exact congrArg f.val (mul_one x)
  map_mul' g h := by
    ext f x
    exact congrArg f.val (mul_assoc x g h).symm

lemma shift_apply [ContinuousMul G] (g : G) (f : s.sections τ) (x : G) :
    (s.shift τ g f).val x = f.val (x * g) := rfl

lemma encode_shift [ContinuousMul G] [s.CompactSound] (g : G) (f : s.sections τ) :
    s.encode τ (s.shift τ g f) = (s.ind τ).ρ g (s.encode τ f) :=
  ((s.compactModel τ).action g f _ fun _ => rfl).symm


omit [TopologicalSpace M] in
lemma kMean_eq [IsTopologicalGroup G] [CompactSpace s.K] [m : MeasurableSpace s.K]
    [BorelSpace s.K] (f : G → ℂ) :
    s.kMean f = ∫ k : s.K, f k ∂(haarProb s.K) := by
  have h : m = borel s.K := BorelSpace.measurable_eq
  subst m
  let := borel s.K
  unfold kMean
  split
  next h =>
    obtain ⟨⟨i, _⟩, p⟩ := h.choose_spec
    rw [eq_haarProb h.choose]
  next h =>
    exact (h ⟨haarProb s.K, ⟨inferInstance, inferInstance⟩, inferInstance⟩).elim

end OAI.NumberTheory.Langlands.IndSpec
