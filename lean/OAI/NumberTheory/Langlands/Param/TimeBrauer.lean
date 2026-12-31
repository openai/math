module

import OAI.NumberTheory.Langlands.Param.FiniteBrauerImpl
public import OAI.NumberTheory.Langlands.Param.IndDefs
public import OAI.NumberTheory.Langlands.TimeDefs
import OAI.NumberTheory.Langlands.ParamInd
import OAI.NumberTheory.Langlands.FiniteTwist
import OAI.NumberTheory.Langlands.FRep.Desc
import OAI.NumberTheory.Langlands.FRep.NoSmall
import OAI.NumberTheory.Langlands.Param.Semisimple

/-!
# Brauer induction on totally disconnected groups with time

In a finite group the dimension-zero virtual representations are additively spanned by
inductions of differences of lines. This remains so here by twisting.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [HasTime G]
    {A : Type*} [AddCommGroup A] (u : Param G →+ A)
    (h1 : u 1 = 0)
    (hind : ∀ (S : Subgroup G) [S.FiniteIndex], IsOpen (S : Set G) →
      ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (f : H →ₜ* G),
        GoodInd f ∧ f.toMonoidHom.range = S ∧
          ∀ P : Param H, P.dim = 1 → u (P.ind f) = u ((1 : Param H).ind f))

include h1 hind

omit [HasTime G] in
private theorem time_brauer_line (P : Param G) (hp : P.dim = 1) : u P = 0 := by
  obtain ⟨H, _, _, f, hf, hr, h⟩ := hind ⊤ isOpen_univ
  have hs : Function.Surjective f := MonoidHom.range_eq_top.mp hr
  simpa only [ind_comp_of_surjective _ hf hs, ← comp_one f, h1] using
    h (P.comp f) (by simpa using hp)

omit h1 in
private theorem time_brauer_ind {F : Type} [Group F] [Finite F]
    [TopologicalSpace F] [DiscreteTopology F] (π : G →ₜ* F) (hπ : Function.Surjective π)
    (s : ℂ) (S : Subgroup F) (P : Param S) (hp : P.dim = 1) :
    let i : S →ₜ* F := ⟨S.subtype, continuous_subtype_val⟩
    u (((P.ind i).comp π).twist s) = u ((((1 : Param S).ind i).comp π).twist s) := by
  intro i
  have hi : GoodInd i :=
    ⟨(isOpen_discrete _).isOpenEmbedding_subtypeVal, inferInstance⟩
  have : (S.comap π.toMonoidHom).FiniteIndex := by
    constructor
    rw [Subgroup.index_comap_of_surjective _ hπ]
    exact Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨H, _, _, f, hf, hr, h⟩ := hind (S.comap π.toMonoidHom)
    (show IsOpen (π ⁻¹' (S : Set F)) from (isOpen_discrete _).preimage π.continuous)
  let a : H →ₜ* S :=
    ⟨(π.comp f).toMonoidHom.codRestrict S fun x =>
      show f x ∈ S.comap π.toMonoidHom by rw [← hr]; exact ⟨x, rfl⟩,
     (π.comp f).continuous.subtype_mk _⟩
  have eqn (R : Param S) : (R.ind i).comp π = (R.comp a).ind f := by
    apply ind_restrict R hi hf 1
    · intro x
      rw [mul_one, one_mul]
      rfl
    · intro z
      obtain ⟨t, rfl⟩ := hπ z
      exact ⟨t, 1, by rw [map_one]⟩
    · intro t v e
      rw [mul_one, one_mul] at e
      have ht : t ∈ f.toMonoidHom.range := by
        rw [hr]
        change π t ∈ S
        rw [e]
        exact v.property
      obtain ⟨x, rfl⟩ := ht
      exact ⟨x, rfl, Subtype.ext e⟩
  rw [eqn, eqn, twist, twist, mul_ind, mul_ind]
  exact (h _ (by simp [hp])).trans (h _ (by simp)).symm

private theorem time_brauer_quot {F : Type} [Group F] [Finite F]
    [TopologicalSpace F] [DiscreteTopology F] (π : G →ₜ* F) (hπ : Function.Surjective π)
    (s : ℂ) (P : Param F) : u ((P.comp π).twist s) = 0 := by
  let v := (u.comp (twistEquiv s).toAddMonoidHom).comp (compHom π).toAddMonoidHom
  refine finite_brauer_zero v ?_ ?_ P
  · exact time_brauer_line u h1 hind _ (by simp)
  · exact fun S _ => time_brauer_ind u hind π hπ s S

/-- Vanishing from dimension-zero tests. The tests are allowed to use any chosen isomorphic
models of the open finite-index subgroups. -/
theorem time_brauer_zero [TotallyDisconnectedSpace G] (P : Param G) :
    u P = 0 := by
  induction P using simple_induction with
  | zero => exact map_zero _
  | add P Q hp hq => rw [map_add, hp, hq, zero_add]
  | simple P hp =>
    obtain ⟨s, hs⟩ := hp.exists_twist_finite
    let R := P.twist s
    let N := R.rep.ρ.ker
    have : N.FiniteIndex := hs
    have := HasTime.locallyCompactSpace (G := G)
    have : DiscreteTopology (G ⧸ N) :=
      QuotientGroup.discreteTopology R.isContinuous_rep.openKer
    let π : G →ₜ* (G ⧸ N) := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
    have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
    let X := R.rep.desc π.toMonoidHom hπ (QuotientGroup.ker_mk' N).le
    let Q := X.toParam fun _ _ => continuous_of_discreteTopology
    have hcomp : Q.comp π = P.twist s := by
      apply ext
      change (X.comp π.toMonoidHom).char = R.char
      simp [X]
    simpa [hcomp] using time_brauer_quot u h1 hind π hπ (-s) Q

end OAI.NumberTheory.Langlands.Param
