module

public import OAI.NumberTheory.Langlands.FiniteTranslates.TranslatesBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Packet
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
# Expanding a central function with semisimple translates

Identify the group algebra image A on the translation representation U with a product
of matrix blocks, using a simple decomposition and Jacobson density. The functional
`X ↦ (Xf)(1)` on A has the trace property and is nondegenerate; A identifies with U via
X ↦ Xf. Follow Paper 8, second half.
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse

open FRep Module

variable {K G I : Type} [Field K] [Group G]
open scoped MonoidAlgebra

/-! ### Choosing the blocks -/

private theorem embeds_zero {X Y : FRep K G} (e : X.Embeds Y)
    {a : K[G]} (h : Y.ρ.asAlgebraHom a = 0) : X.ρ.asAlgebraHom a = 0 := by
  obtain ⟨i, hi⟩ := e
  exact LinearMap.ext fun x => hi (by rw [i.comm_alg, h]; simp)

private theorem prod_zero (X Y : FRep K G) (a : K[G])
    (x : X.ρ.asAlgebraHom a = 0) (y : Y.ρ.asAlgebraHom a = 0) :
    (X.prod Y).ρ.asAlgebraHom a = 0 := by
  refine LinearMap.ext fun z => Prod.ext ?_ ?_
  · change X.fst Y _ = 0
    rw [Hom.comm_alg, x]
    rfl
  · change X.snd Y _ = 0
    rw [Hom.comm_alg, y]
    rfl

private def HasBlocks (U : FRep K G) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (V : I → FRep K G),
    (∀ i, (V i).Simple) ∧ (∀ i, (V i).Embeds U) ∧
    (Pairwise fun i j => ¬(V i).Iso (V j)) ∧
    ∀ a : K[G], (∀ i, (V i).ρ.asAlgebraHom a = 0) → U.ρ.asAlgebraHom a = 0

private theorem blocks {U : FRep K G} (s : U.Semisimple) : HasBlocks U := by
  apply s.induction (P := HasBlocks)
  · rintro X Y h ⟨I, fin, V, simple, em, d, z⟩
    exact ⟨I, fin, V, simple, fun i => (em i).trans h.embeds, d,
      fun a h' => embeds_zero h.symm.embeds (z a h')⟩
  · exact ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, fun i => i.elim,
      fun {i} => i.elim, fun _ _ => LinearMap.ext fun _ => rfl⟩
  · rintro X Y x _ ⟨I, fin, V, simple, em, d, z⟩
    have em' (i) : (V i).Embeds (X.prod Y) :=
      (em i).trans ⟨X.inr Y, fun _ _ e => congrArg Prod.snd e⟩
    by_cases p : ∃ i, X.Iso (V i)
    · obtain ⟨i, e⟩ := p
      exact ⟨I, fin, V, simple, em', d, fun a h =>
        prod_zero X Y a (embeds_zero e.embeds (h i)) (z a h)⟩
    · refine ⟨Option I, inferInstance, fun i => i.elim X V, ?_, ?_, ?_, fun a h =>
        prod_zero X Y a (h none) (z a (fun i => h (some i)))⟩
      · rintro (_|i)
        · exact x
        · exact simple i
      · rintro (_|i)
        · exact (ses_prod X Y).embeds
        · exact em' i
      · rintro (_|i) (_|j) ne e
        · exact ne rfl
        · exact p ⟨j, e⟩
        · exact p ⟨i, e.symm⟩
        · exact d (fun h => ne (congrArg _ h)) e

/-! ### Tracial functional on the group algebra -/

variable {f : G → K} (h : FiniteTranslates f) (hc : ∀ x y, f (x * y) = f (y * x))

private def orbit : K[G] →ₗ[K] translateRep h :=
  (LinearMap.applyₗ h.vec).comp (translateRep h).ρ.asAlgebraHom.toLinearMap

private def tr : K[G] →ₗ[K] K := (h.ev 1).comp (orbit h)

private theorem orbit_of (g : G) : orbit h (MonoidAlgebra.of K G g) =
    (translateRep h).ρ g h.vec := by
  change (translateRep h).ρ.asAlgebraHom _ _ = _
  rw [Representation.asAlgebraHom_of]

private theorem orbit_surj : Function.Surjective (orbit h) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← h.span_vec, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact ⟨_, orbit_of h g⟩

private theorem orbit_mul (a b : K[G]) :
    orbit h (a * b) = (translateRep h).ρ.asAlgebraHom a (orbit h b) := by
  change (translateRep h).ρ.asAlgebraHom _ _ = _
  rw [map_mul]
  rfl

private theorem tr_of (g : G) : tr h (MonoidAlgebra.of K G g) = f g := by
  rw [tr, LinearMap.comp_apply, orbit_of, h.ev_one_ρ_vec]

include hc in
private theorem tr_symm (a b : K[G]) : tr h (a * b) = tr h (b * a) := by
  induction a using MonoidAlgebra.induction_on with
  | add _ _ r s => rw [add_mul, mul_add, map_add, map_add, r, s]
  | smul _ _ r => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, r]
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of t => rw [← map_mul, ← map_mul, tr_of, tr_of, hc]
    | add _ _ r s => rw [add_mul, mul_add, map_add, map_add, r, s]
    | smul _ _ r => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, r]

include hc in
private theorem tr_nondeg (a : K[G]) (ha : ∀ d, tr h (d * a) = 0) :
    (translateRep h).ρ.asAlgebraHom a = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨b, rfl⟩ := orbit_surj h x
  rw [← orbit_mul]
  refine Subtype.ext (funext fun g => ?_)
  have e : tr h (MonoidAlgebra.of K G g * (a * b)) = 0 := by
    rw [← mul_assoc, tr_symm h hc, ← mul_assoc, ha]
  rw [tr, LinearMap.comp_apply, orbit_mul, Representation.asAlgebraHom_of,
    h.ev_ρ, one_mul] at e
  exact e

/-! ### The packet -/

include hc in
private theorem orbit_descend {V : I → FRep K G}
    (surj : Function.Surjective (act V))
    (ker : ∀ a, act V a = 0 ↔ (translateRep h).ρ.asAlgebraHom a = 0) :
    ∃ e : Blocks V ≃ₗ[K] translateRep h, ∀ a, e (act V a) = orbit h a := by
  obtain ⟨s, hs⟩ := projective_lifting_property (act V).toLinearMap LinearMap.id surj
  let m := orbit h ∘ₗ s
  have me (a) : m (act V a) = orbit h a := by
    have z : act V (s (act V a) - a) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact DFunLike.congr_fun hs _
    change orbit h _ = _
    rw [← sub_eq_zero, ← map_sub]
    change (translateRep h).ρ.asAlgebraHom _ _ = 0
    rw [(ker _).mp z]
    rfl
  have inj : Function.Injective m := by
    refine (injective_iff_map_eq_zero m).mpr fun X hx => ?_
    obtain ⟨a, rfl⟩ := surj X
    rw [me] at hx
    exact (ker _).mpr (tr_nondeg h hc a fun b => by
      rw [tr, LinearMap.comp_apply, orbit_mul, hx, map_zero, map_zero])
  have surj' : Function.Surjective m := fun x => by
    obtain ⟨a, rfl⟩ := orbit_surj h x
    exact ⟨_, me a⟩
  exact ⟨LinearEquiv.ofBijective m ⟨inj, surj'⟩, me⟩

variable [IsAlgClosed K] [TopologicalSpace K] [TopologicalSpace G]

include hc in
theorem packet (s : (translateRep h).Semisimple) (c : (translateRep h).IsContinuous) :
    ∃ (I : Type) (_ : Fintype I) (V : I → FRep K G) (u : I → K),
      Packet f (translateRep h).dim V u ∧ ∀ i, (V i).Embeds (translateRep h) := by
  obtain ⟨I, fin, V, simple, em, d, z⟩ := blocks s
  have ne := fun i => (simple i).nontrivial
  have surj : Function.Surjective (act V) := fun X => by
    obtain ⟨a, ha⟩ := density_simple_algClosed V simple d X
    exact ⟨a, funext ha⟩
  have ker (a) : act V a = 0 ↔ (translateRep h).ρ.asAlgebraHom a = 0 :=
    ⟨fun ha => z a (congrFun ha), fun ha => funext fun i => embeds_zero (em i) ha⟩
  obtain ⟨e, he⟩ := orbit_descend h hc surj ker
  let l := h.ev 1 ∘ₗ e.toLinearMap
  have le (a) : l (act V a) = tr h a := congrArg (h.ev 1) (he a)
  have ls (X Y) : l (X * Y) = l (Y * X) := by
    obtain ⟨a, rfl⟩ := surj X
    obtain ⟨b, rfl⟩ := surj Y
    rw [← map_mul, ← map_mul, le, le]
    exact tr_symm h hc a b
  obtain ⟨u, hu⟩ := weights ne l ls
  have nd (X) (hx : ∀ Y, wtrace V u (Y * X) = 0) : X = 0 := by
    obtain ⟨a, rfl⟩ := surj X
    exact (ker _).mpr (tr_nondeg h hc a fun b => by rw [← le, map_mul, hu, hx])
  refine ⟨I, fin, V, u, ⟨fun i => c.of_embeds (em i), simple, d, weights_nonzero ne nd,
    ?_, ?_, surj, nd⟩, em⟩
  · intro g
    rw [← tr_of h, ← le, hu, wtrace_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have : act V (MonoidAlgebra.of K G g) i = (V i).ρ g :=
      Representation.asAlgebraHom_of _ _
    rw [this]
    rfl
  · rw [FRep.dim, ← e.finrank_eq, finrank_pi_fintype]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [sq]
    exact finrank_linearMap K K (V i) (V i)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse
