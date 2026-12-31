module

public import OAI.NumberTheory.Langlands.SmRep.InductionDual
public import OAI.NumberTheory.Langlands.SmRep.InductionTwist
public import OAI.NumberTheory.Langlands.SmRep.TwistDual
public import OAI.NumberTheory.Langlands.SmRep.Positive
public import OAI.NumberTheory.Langlands.SmRep.Schur
public import OAI.NumberTheory.Langlands.SmRep.DualLength

/-!
# Unitarity of compact induction

Normalized compact induction preserves unitarizability. Conversely, if the
inducing representation has Hermitian duality and induction is irreducible
admissible, induction reflects unitarizability.

-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open _root_.Topology
open scoped ComplexConjugate

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

variable {f : H →ₜ* G} {χ : H →ₜ* ℂˣ} {π : SmRep H}

/-- Condition on a twist normalizing induction to transport Hermitian forms. -/
def NormalizingTwist (f : H →ₜ* G) (χ : H →ₜ* ℂˣ) : Prop :=
  ∀ h, conj (χ h : ℂ) * (χ h : ℂ) = relMod f h

variable (hχ : NormalizingTwist f χ)

def Hom.twistForm (T : π.conjugate.Hom π.dual) :
    (π.twist χ).conjugate.Hom ((π.twist χ).relDual f) where
  toLinearMap := (π.twistDual χ).toHom.toLinearMap ∘ₗ T.toLinearMap
  comm' := by
    intro h v
    obtain ⟨v, rfl⟩ := (π.twist χ).bar.surjective v
    rw [← bar_ρ, twist_ρ]
    refine (π.twist χ).dual_ext fun u => ?_
    obtain ⟨u, rfl⟩ := ((π.twist χ).ρ_bijective h).surjective u
    rw [relDual_eval, twist_ρ]
    change T.pairing (π.bar ((χ h : ℂ) • π.ρ h v)) ((χ h : ℂ) • π.ρ h u) =
      relMod f h * T.pairing (π.bar v) u
    rw [map_smulₛₗ π.bar, bar_ρ, map_smul (f := T.pairing), LinearMap.smul_apply,
      map_smul, pairing_invariant, smul_eq_mul, smul_eq_mul, ← mul_assoc, hχ h]

lemma Hom.eval_twistForm (T : π.conjugate.Hom π.dual) (x y) :
    (π.twist χ).eval (T.twistForm hχ x) y = T.pairing x y := rfl

lemma Hom.twistForm_injective (T : π.conjugate.Hom π.dual) (hT : Function.Injective T) :
    Function.Injective (T.twistForm hχ) := (π.twistDual χ).injective.comp hT

def Hom.indFormFn (T : π.conjugate.Hom π.dual) :
    ((π.twist χ).cind f).conjugate.Hom (((π.twist χ).relDual f).ind f) :=
  (cindToInd _ f).comp <|
    ((T.twistForm hχ).cind f).comp (cindConjugate _ f).symm.toHom

lemma Hom.indFormFn_injective (T : π.conjugate.Hom π.dual) (hT : Function.Injective T) :
    Function.Injective (T.indFormFn hχ) :=
  cindToInd_injective.comp (((T.twistForm hχ).injective_cind f
    (T.twistForm_injective hχ hT)).comp (cindConjugate _ f).symm.injective)

namespace Mass

open Topology.Langlands

variable (μ : Mass f) (T : π.conjugate.Hom π.dual)

def indForm :
    ((π.twist χ).cind f).conjugate.Hom ((π.twist χ).cind f).dual :=
  (μ.dualHom _).comp (T.indFormFn hχ)

lemma pairing_indForm (v w) :
    (μ.indForm hχ T).pairing v w = μ.val (pairingDensity (T.indFormFn hχ v) w) := rfl

lemma positive_indForm (hT : T.Positive) : (μ.indForm hχ T).Positive := by
  intro v hv
  rw [pairing_indForm]
  have hn : ∃ g, (π.twist χ).evalCind f g v ≠ 0 := by
    by_contra! h
    exact hv (ext_cind _ _ fun g => by rw [h, map_zero])
  obtain ⟨g, hg⟩ := hn
  exact μ.pos (fun x => hT.nonneg ((π.twist χ).evalCind f x v))
    ⟨g, hT _ hg⟩

lemma indForm_smul (z : ℂ) :
    μ.indForm hχ (z • T) = z • μ.indForm hχ T := by
  refine Hom.ext_eval fun v w => ?_
  obtain ⟨v, rfl⟩ := ((π.twist χ).cind f).bar.surjective v
  rw [Hom.smul_apply, map_smul, LinearMap.smul_apply,
    ← Hom.pairing_apply, ← Hom.pairing_apply, pairing_indForm, pairing_indForm, ← map_smul]
  refine congrArg μ.val (dens_ext fun g => ?_)
  rw [map_smul]
  change π.eval ((z • T) _) _ = z • π.eval (T _) _
  rw [Hom.smul_apply, map_smul, LinearMap.smul_apply]

lemma indForm_single (hf : IsClosedEmbedding f) (x : G) {K : Subgroup G} (hK : IsCO K)
    (u v : (π.twist χ).fixed (indStab f x K)) :
    (μ.indForm hχ T).pairing
      (((π.twist χ).cind f).bar ((π.twist χ).indSingle f x hK u))
      ((π.twist χ).indSingle f x hK v)
    = μ.vol hf x hK * T.pairing (π.bar u) v := by
  let w := (π.twist χ).indSingle f x hK u
  have hw : ((π.twist χ).cind f).bar w ∈ ((π.twist χ).cind f).conjugate.fixed K :=
    fun k hk => by rw [← bar_ρ, indSingle_fixed hK u k hk]
  refine (μ.dualHom_single hf x hK ((T.indFormFn hχ).mem_fixed hw) v).trans ?_
  change μ.vol hf x hK * T.pairing
    (π.bar ((π.twist χ).evalCind f x ((π.twist χ).indSingle f x hK u))) v = _
  rw [indSingle_self]

variable [T2Space G] [TotallyDisconnectedSpace G]

lemma positive_indForm_iff (hf : IsClosedEmbedding f) :
    (μ.indForm hχ T).Positive ↔ T.Positive := by
  refine ⟨fun h v hv => ?_, μ.positive_indForm hχ T⟩
  obtain ⟨K, hK, hvK⟩ := exists_fixed_indStab (π := π.twist χ) hf.isInducing 1 v
  have hp := h ((π.twist χ).indSingle f 1 hK ⟨v, hvK⟩) (by
    intro he
    apply hv
    have eq := congrArg ((π.twist χ).evalCind f 1) he
    rw [indSingle_self, map_zero] at eq
    exact eq)
  rw [μ.indForm_single hχ T hf, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hp
  exact pos_of_mul_pos_right hp (μ.vol_pos hf _ _).le

lemma indForm_injective (hf : IsClosedEmbedding f) (hT : Function.Injective T) :
    Function.Injective (μ.indForm hχ T) :=
  (μ.dualHom_injective hf _).comp (T.indFormFn_injective hχ hT)

end Mass

variable [T2Space G] [SecondCountableTopology G]

lemma Unitarizable.cind (h : π.Unitarizable) (hf : IsClosedEmbedding f)
    (hn : NormalizingTwist f χ) :
    ((π.twist χ).cind f).Unitarizable := by
  obtain ⟨T, hT⟩ := h.positive
  obtain ⟨μ⟩ := Mass.nonempty hf
  exact (μ.positive_indForm hn T hT).unitarizable

variable [TotallyDisconnectedSpace G]

lemma Unitarizable.of_cind (h : ((π.twist χ).cind f).Unitarizable)
    (hf : IsClosedEmbedding f) (hn : NormalizingTwist f χ)
    (hi : ((π.twist χ).cind f).Irred) (ha : ((π.twist χ).cind f).Admissible)
    (he : π.conjugate.IsIso π.dual) :
    π.Unitarizable := by
  obtain ⟨e⟩ := he
  obtain ⟨μ⟩ := Mass.nonempty hf
  have h0 : μ.indForm hn e.toHom ≠ 0 := by
    intro hz
    have := hi.conjugate.nontrivial
    obtain ⟨x, y, hxy⟩ := exists_pair_ne ((π.twist χ).cind f).conjugate
    exact hxy (μ.indForm_injective hn e.toHom hf e.injective (by rw [hz]; rfl))
  obtain ⟨S, hS⟩ := h.positive
  obtain ⟨z, rfl⟩ := hi.conjugate.exists_smul (hi.dual ha) h0 S
  rw [← μ.indForm_smul, μ.positive_indForm_iff hn _ hf] at hS
  exact hS.unitarizable

end OAI.NumberTheory.Langlands.SmRep
