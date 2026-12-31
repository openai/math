module

public import OAI.NumberTheory.Langlands.ArchClosure
public import OAI.NumberTheory.Langlands.GaloisMap
import OAI.NumberTheory.Langlands.PadicLocalField
import OAI.NumberTheory.Langlands.AlgClosure.Countable
import OAI.NumberTheory.Langlands.GaloisDense

/-!
# Second countability of absolute Galois groups of local fields

In fact restriction along any subfield gives an injection on absolute
Galois groups, by density.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open TopologicalSpace

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

private lemma dense_aux (B : Type) [NontriviallyNormedField B] [LocalFld B]
    [Algebra B K] [NormSMulClass B K] (hd : DenseRange (algebraMap ℚ B)) :
    Dense {x : AlgClosure K | IsAlgebraic ℚ x} := by
  have := LocalFld.finiteDimensional B K
  have : NormSMulClass B (AlgClosure K) := normSMulClass_of_norm_algebraMap fun x ↦ by
    rw [IsScalarTower.algebraMap_apply B K (AlgClosure K) x,
      norm_algebraMap'', norm_algebraMap'']
  let := toNormedAlgebra B (AlgClosure K)
  exact dense_algebraic hd

lemma dense_isAlgebraic : Dense {x : AlgClosure K | IsAlgebraic ℚ x} := by
  rcases LocalFld.dichotomy K with h | h
  · let := archAlgebra K
    exact dense_aux K ℝ Rat.denseRange_cast
  · let := resAlgebra K
    exact dense_aux K ℚ_[(resChar K).val] (Padic.denseRange_ratCast _)

namespace ClosureHom

variable {K} {F : Type} [Field F]

open IntermediateField in
lemma denseRange_bar_local (f : ClosureHom F K) : DenseRange f.bar := by
  let := f.bar.toAlgebra
  have : CharZero (AlgClosure F) := ⟨by
    intro m n e
    apply Nat.cast_injective (R := AlgClosure K)
    simpa using congrArg f.bar e⟩
  refine (dense_isAlgebraic K).mono fun x hx ↦ ?_
  have hx' : IsIntegral (AlgClosure F) x := (show IsAlgebraic ℚ x from hx).isIntegral.tower_top
  have := adjoin.finiteDimensional hx'
  change x ∈ (⊥ : IntermediateField (AlgClosure F) (AlgClosure K))
  rw [← eq_bot_of_isAlgClosed_of_isAlgebraic (AlgClosure F)⟮x⟯]
  exact mem_adjoin_simple_self _ _

lemma galMap_injective_local (f : ClosureHom F K) :
    Function.Injective f.galMap := by
  intro σ τ e
  ext x
  exact f.denseRange_bar_local.equalizer
    (show Continuous σ from continuous_const_smul σ)
    (show Continuous τ from continuous_const_smul τ)
    (by ext; simp [← bar_galMap, e]) ▸ rfl

end ClosureHom

instance : SecondCountableTopology (AlgClosure K) := by
  let f := ClosureHom.of (algebraMap ℚ K)
  have : SeparableSpace (AlgClosure K) :=
    ⟨Set.range f.bar, Set.countable_range _, f.denseRange_bar_local⟩
  exact UniformSpace.secondCountable_of_separable ..

instance : SecondCountableTopology (AbsGal K) :=
  let f := ClosureHom.of (algebraMap ℚ K)
  (f.galMap.continuous.isClosedEmbedding f.galMap_injective_local).isEmbedding.secondCountableTopology

end OAI.NumberTheory.Langlands
