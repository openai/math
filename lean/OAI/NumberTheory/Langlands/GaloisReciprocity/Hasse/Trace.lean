module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GlobalHodge

/-!
# Trace formula for coefficient projectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open AlgebraicGeometry.Langlands.EtaleTheory FRep
open scoped TensorProduct

variable {F E : Type} [Field F] [NumberField F] [Field E]
  [Cohomology] [FiniteDimensionality] {l : ℕ} [Fact l.Prime]
  (j : E →+* QpBar l) (m : ℕ)

namespace Piece

variable (P : Piece F E)

theorem diagonal_mul (g h : P.G) (z) :
    P.diagonal j m g (P.diagonal j m h z) = P.diagonal j m (g*h) z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb =>
    let y : P.tens j m := a; let z : P.tens j m := b
    change P.diagonal j m g (P.diagonal j m h (y+z)) = P.diagonal j m _ (y+z)
    rw [map_add, map_add, map_add]; exact congrArg₂ _ ha hb
  | tmul x u =>
    unfold diagonal
    rw [right_mul, Var.repMap_comp, map_mul]
    rfl

theorem mem_diagonal_range (z) :
    z ∈ ((P.tens j m).averageEnd (P.diagonal j m)).range ↔ ∀ g, P.diagonal j m g z = z :=
  FRep.mem_averageRange _ _ (P.diagonal_mul j m) z

theorem trace_V {T : ∀ X : FRep (QpBar l) (AbsGal F), X.Hom X → QpBar l}
    (h : CyclicTrace T) :
    T (P.V j m) (.id _) =
    (Fintype.card P.G : QpBar l)⁻¹ *
      ∑ g : P.G, T _ (Var.repMap l m (P.right g)) * j (P.U.char g) := by
  rw [V, h.averageRange _ _ (P.diagonal_mul j m)]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← FRep.char_map]
  exact h.tensorEnd ..

theorem char_V (σ : AbsGal F) :
    (P.V j m).char σ =
    (Fintype.card P.G : QpBar l)⁻¹ * ∑ g : P.G,
      LinearMap.trace _ _ ((Var.repMap l m (P.right g)).toLinearMap ∘ₗ (P.Y.rep l m).ρ σ)
        * j (P.U.char g) :=
  P.trace_V j m (cyclicTrace_char _ σ)

theorem dual_char_V (σ : AbsGal F) :
    (P.dual.V j m).char σ =
    (Fintype.card P.G : QpBar l)⁻¹ * ∑ g : P.G,
      LinearMap.trace _ _ ((Var.repMap l m (P.right g)).toLinearMap ∘ₗ (P.Y.rep l m).ρ σ)
        * j (P.U.dual.char g) := P.dual.char_V j m σ

theorem char_V_selfDual [ComponentTrace] (h : P.SelfDual) :
    (P.V j m).char = (P.dual.V j m).char := by
  funext σ
  rw [char_V, dual_char_V]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : P.Y.FixesComponent (P.right g)
  · rw [h g hg]
  · rw [ComponentTrace.vanishes _ _ _ _ (P.right_finite g) hg, zero_mul, zero_mul]

end Piece

namespace System

variable (L : System F E)

theorem char_V (σ : AbsGal F) :
    (L.V j m).char σ = ∑ i, ((L.obj i).V j m).char σ := by
  rw [V, FRep.char_pi, Finset.sum_apply]

theorem dual_char_V (σ : AbsGal F) :
    (L.dual.V j m).char σ = ∑ i, ((L.obj i).dual.V j m).char σ :=
  L.dual.char_V j m σ

theorem char_V_selfDual [ComponentTrace] (h : L.SelfDual) :
    (L.V j m).char = (L.dual.V j m).char := by
  funext σ
  rw [char_V, dual_char_V]
  exact Finset.sum_congr rfl fun i _ => congrFun ((L.obj i).char_V_selfDual j m (h i)) _

end System

variable [PeriodRings] [PeriodRingFacts] [HodgeTrace] [GlobalHodge]
  (ι : QpBar l ≃+* ℂ) (σ : E →+* ℂ) (η : F →+* ℂ) (a : ℤ)

theorem Piece.hodge_trace (P : Piece F E) :
    P.hodge σ η m a =
    ι ((P.V (ι.symm.toRingHom.comp σ) m).htTrace (ι.symm.toRingHom.comp η) (.id _) (-a)) := by
  rw [Piece.hodge, P.trace_V _ _ (cyclicTrace_ht _ _), map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [GlobalHodge.comparison _ _ _ _ (P.right_finite g)]
  simp

theorem System.ht_hodge (L : System F E) :
    (((L.rep σ m ι).ht (ι.symm.toRingHom.comp η)).count (-a) : ℂ) = L.hodge σ η m a := by
  rw [← map_natCast ι, ← htTrace_id, System.rep, System.V, System.hodge,
    (cyclicTrace_ht _ _).pi_id, map_sum]
  exact Finset.sum_congr rfl fun i _ => ((L.obj i).hodge_trace ..).symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
