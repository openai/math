module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.Spec
public import OAI.NumberTheory.Transcendence.Modularity.CNL.Binary
import OAI.NumberTheory.Transcendence.Modularity.CNL.BaseChangePS

/-!
# Absolute integrality of completed tensor products

Over a compact characteristic zero DVR, absolute domains in CNL admit
finite coproducts which are absolute domains.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open Function IsLocalRing
open scoped TensorProduct

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]

namespace Binary

variable {R S T : CNL O} {f : R →ₐ[O] T} {g : S →ₐ[O] T}

lemma domain [IsDomain R] [Module.IsTorsionFree O R]
    (h : Binary f g) (hs : S.AbsDomain) : IsDomain T := by
  have := hs.torsionFree
  suffices NoZeroDivisors T from NoZeroDivisors.to_isDomain _
  constructor
  intro x y hxy
  by_contra! hn
  obtain ⟨a,ha,hx⟩ := h.protect hs.strict hn.1
  obtain ⟨b,hb,hy⟩ := h.protect hs.strict hn.2
  obtain ⟨p,hp,hn,_,_⟩ := exists_finite_prime (mul_ne_zero ha hb)
  obtain ⟨e,-⟩ := h.specialize_tensor hs.strict p hp.ne_top
  have := hs.tensor_domain (R ⧸ p)
  have ht := (Ideal.Quotient.isDomain_iff_prime _).mp (e.injective.isDomain _)
  exact (ht.mem_or_mem (hxy ▸ Ideal.zero_mem _)).elim
    (hx p (fun ha => hn (p.mul_mem_right _ ha))) (hy p (fun hb => hn (p.mul_mem_left _ hb)))

lemma absDomain (h : Binary f g) (hr : R.AbsDomain) (hs : S.AbsDomain) (ht : T.Strict) : T.AbsDomain := by
  have := hr.domain
  have := hr.torsionFree
  have := hs.torsionFree
  have := h.domain hs
  refine ⟨ht, inferInstance, ?_, ?_⟩
  · obtain ⟨p,hp,-,_,_⟩ := exists_finite_prime (one_ne_zero (α := R))
    obtain ⟨e,-⟩ := h.specialize_tensor hs.strict p hp.ne_top
    have := hs.tensor_domain (R ⧸ p)
    let q := e.toAlgHom.comp (Ideal.Quotient.mkₐ O _)
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    intro x y h
    apply FaithfulSMul.algebraMap_injective O ((R ⧸ p) ⊗[O] S)
    rw [← q.commutes, ← q.commutes, h]
  · intro U _ _ _ _
    have : IsDomain (tensor U hr.strict) := hr.base_change U
    have : Module.IsTorsionFree O (tensor U hr.strict) :=
      inferInstanceAs (Module.IsTorsionFree O (U ⊗[O] R))
    obtain ⟨_,bin⟩ := h.assoc (tensor_bin U ht) (tensor_bin U hr.strict)
    exact bin.domain hs

end Binary

private lemma partial_coprod {ι : Type} (R : ι → CNL O) (h : ∀ i, (R i).AbsDomain)
    (d : ι → ℕ) (hd : ∀ i, ringKrullDim (R i) ≤ d i + 1)
    (s : Finset ι) :
    ∃ (T : CNL O) (inc : ∀ i ∈ s, R i →ₐ[O] T),
      (∀ (B : CNL O) (f : ∀ i, R i →ₐ[O] B),
        ∃! g : T →ₐ[O] B, ∀ i hi, g.comp (inc i hi) = f i) ∧
      T.AbsDomain ∧ ringKrullDim T ≤ (∑ i ∈ s, d i : ℕ) + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨base O, fun i hi => False.elim (by simp at hi), ?_, absDomain_base _, ?_⟩
    · intro B f
      exact ⟨Algebra.ofId O B, by simp, fun g _ => AlgHom.ext (fun x => g.commutes x)⟩
    · simpa using (IsDiscreteValuationRing.ringKrullDim_eq_one O).le
  | @insert i s hi ih =>
    obtain ⟨S,inc,up,hs,dim⟩ := ih
    obtain ⟨T,u,v,bin,strict⟩ := Binary.exists_binary (h i).strict S
    let inc' (j) (hj : j ∈ insert i s) : R j →ₐ[O] T :=
      if hjs : j ∈ s then v.comp (inc j hjs) else
        (show i = j by symm; simpa [hjs] using hj) ▸ u
    refine ⟨T,inc',?_, bin.absDomain (h i) hs (strict hs.strict), ?_⟩
    · intro B f
      obtain ⟨a,ha,uniq⟩ := up B f
      obtain ⟨g,gu,gv⟩ := bin.lift B (f i) a
      refine ⟨g, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · simpa [inc',hi]
        · simpa [inc',hj,← AlgHom.comp_assoc,gv] using ha j hj
      · intro g' hg
        apply bin.ext B
        · rw [gu]
          simpa [inc',hi] using hg i (by simp)
        · rw [gv]
          refine uniq _ (fun j hj => ?_)
          simpa [inc',hj,AlgHom.comp_assoc] using hg j (Finset.mem_insert_of_mem hj)
    · have := hs.torsionFree
      rw [dim_add_fiber O S, IsDiscreteValuationRing.ringKrullDim_eq_one, add_comm 1,
        ENat.WithBot.add_le_add_one_right_iff] at dim
      rw [Finset.sum_insert hi, Nat.cast_add, add_right_comm]
      exact (bin.dimension hs.strict).trans (add_le_add (hd i) dim)

theorem CoproductTheory.assemblyStep : CoproductTheory where
  coproduct R h d hd := by
    obtain ⟨T,inc,up,hs,dim⟩ := partial_coprod R h d hd Finset.univ
    exact ⟨T, fun i => inc i (Finset.mem_univ _), fun B f => by simpa using up B f, hs, dim⟩
  absDomain_ps h σ _ := h.ps σ

end OAI.NumberTheory.Transcendence.Modularity.CNL
