module

public import OAI.NumberTheory.Langlands.PeriodConstants

/-!
# Descent by trace

A period on a finite-index subgroup belongs to the period span provided
the constants on the subgroup separate cosets. In particular de Rham
admissibility descends.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {k E G A : Type} [Field k] [Field E] [Algebra k E] [Group G]

namespace PeriodAux

variable (H : Subgroup G)

/-- Sum over coset representatives. -/
theorem sum_reps_fixed {M : Type} [AddCommGroup M] [Module E M]
    (ρ : Representation E G M) [Fintype (G ⧸ H)]
    (r : G ⧸ H → G) (hr : ∀ q, (r q : G ⧸ H) = q)
    (x : M) (hx : ∀ h ∈ H, ρ h x = x) (g : G) :
    ρ g (∑ q, ρ (r q) x) = ∑ q, ρ (r q) x := by
  rw [map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun q => ?_)
  let a := r (g • q)
  have hm : a⁻¹ * (g * r q) ∈ H := by
    apply QuotientGroup.eq.mp
    rw [show (a : G ⧸ H) = _ from hr _]
    exact congrArg (g • ·) (hr q).symm
  rw [← Module.End.mul_apply, ← map_mul, ← mul_inv_cancel_left a (g * _), map_mul,
    Module.End.mul_apply, hx _ hm]
  rfl

/-- Artin independence with unit separation and module coefficients. -/
theorem mem_of_separated {I C S M : Type} [Fintype I] [Monoid C]
    [CommRing S] [AddCommGroup M] [Module S M]
    (χ : I → C →* S) (j : I) (h : ∀ i, i ≠ j → ∃ a, IsUnit (χ j a - χ i a))
    {P : Submodule S M} {x : I → M} (hx : ∀ a, ∑ i, χ i a • x i ∈ P) :
    x j ∈ P := by
  classical
  suffices ∀ s : Finset I, j ∉ s → ∀ y : I → M,
      (∀ a, χ j a • y j + ∑ i ∈ s, χ i a • y i ∈ P) → y j ∈ P from
    this (Finset.univ.erase j) (by simp) x fun a => by
      rw [Finset.add_sum_erase _ (fun i => χ i a • x i) (Finset.mem_univ j)]
      exact hx _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ y hy
    simpa using hy 1
  | @insert i s hi ih =>
    intro hj y hy
    simp only [Finset.mem_insert, not_or] at hj
    obtain ⟨b, hb⟩ := h i (Ne.symm hj.1)
    have hsum a : ∑ u ∈ insert j (insert i s), χ u a • y u ∈ P := by
      rw [Finset.sum_insert (by simp [hj])]
      exact hy _
    let z u := (χ u b - χ i b) • y u
    have hz a : ∑ u ∈ insert j (insert i s), χ u a • z u ∈ P := by
      have hh := P.sub_mem (hsum (a * b)) (P.smul_mem (χ i b) (hsum a))
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib] at hh
      convert hh using 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_mul, mul_smul, smul_comm (χ i b), ← smul_sub, ← sub_smul]
    have hzj : z j ∈ P := ih hj.2 z fun a => by
      specialize hz a
      rw [Finset.sum_insert (by simp [hj]), Finset.sum_insert hi,
        show z i = 0 by simp [z], smul_zero, zero_add] at hz
      exact hz
    simpa [z, ← mul_smul] using P.smul_mem (↑hb.unit⁻¹ : S) hzj

end PeriodAux

namespace FRep

section

open scoped TensorProduct

variable [CommRing A] [Algebra k A]
    (X : FRep E G) {σ : Representation k G A} (h : PeriodAction σ)
    (H : Subgroup G) [Finite (G ⧸ H)]

include h in
theorem mem_periodSpan_of_subgroup
    {C : Type} [Monoid C] (e : C →* A) (he : ∀ a g, g ∈ H → σ g (e a) = e a)
    (hs : ∀ g, g ∉ H → ∃ a, IsUnit (e a - σ g (e a)))
    (x : PT k E X A) (hx : ∀ g ∈ H, X.diag σ g x = x) : x ∈ X.periodSpan σ := by
  let := Fintype.ofFinite (G ⧸ H)
  let r (q : G ⧸ H) := q.out
  have hr (q : G ⧸ H) : (r q : G ⧸ H) = q := q.out_eq
  let j : G ⧸ H := (1 : G)
  have hj : r j ∈ H := by
    have := QuotientGroup.eq.mp (hr j).symm
    simpa using this
  let i : A →ₐ[k] E ⊗[k] A := Algebra.TensorProduct.includeRight
  let χ (q : G ⧸ H) : C →* (E ⊗[k] A) :=
    (i.comp (h.alg (r q))).toMonoidHom.comp e
  rw [← hx _ hj]
  refine PeriodAux.mem_of_separated χ j ?_ (x := fun q => X.diag σ (r q) x) ?_
  · intro q hq
    have hn : r q ∉ H := by
      intro hz
      apply hq
      rw [← hr q]
      exact (QuotientGroup.eq.mpr (show (1 : G)⁻¹ * r q ∈ H by simpa)).symm
    obtain ⟨a, ha⟩ := hs _ hn
    refine ⟨a, ?_⟩
    change IsUnit (i (σ (r j) (e a)) - i (σ (r q) (e a)))
    rw [he _ _ hj, ← map_sub]
    exact ha.map i
  · intro a
    let y := PT.rmul k E X (e a) x
    have hy g (hg : g ∈ H) : X.diag σ g y = y := by
      unfold y
      rw [h.diag_rmul, hx _ hg, he _ _ hg]
    have heq q : χ q a • X.diag σ (r q) x = X.diag σ (r q) y := by
      unfold y
      rw [h.diag_rmul, ← PT.one_tmul_smul]
      rfl
    simp_rw [heq]
    exact mem_periodSpan (PeriodAux.sum_reps_fixed H (X.diag σ) r hr y hy)

end

variable [PeriodRings] [PeriodRingModel] {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] E]
    {G' : Type} [Group G'] {i : G →* Gp p} {f : G' →* G}

theorem mem_dRSpan_comp (hi : Function.Injective i) (ho : IsOpen (Set.range (i.comp f)))
    {X : FRep E G} {x : PT ℚ_[p] E X (BdR p)}
    (hx : x ∈ (X.comp f).DdR (i.comp f)) :
    x ∈ X.periodSpan (BdR.rep i) := by
  let H := f.range
  let K := fixedBase (i.comp f)
  have : FiniteDimensional ℚ_[p] K := fixedBase.finite ho
  have mem g (hg : ∀ x : K, i g x = (x : QpBar p)) : g ∈ H := by
    have hm : i g ∈ K.fixingSubgroup := hg
    rw [fixedBase.fixing ho] at hm
    obtain ⟨g', h⟩ := hm
    exact ⟨g', hi h⟩
  have : Finite (G ⧸ H) := by
    refine Finite.of_injective (fun q => (i q.out).toAlgHom.comp K.val) ?_
    intro q r h
    suffices q.out⁻¹ * r.out ∈ H by simpa using QuotientGroup.eq.mpr this
    apply mem
    intro a
    have he : i q.out a = i r.out a := DFunLike.congr_fun h a
    rw [map_mul, map_inv, AlgEquiv.mul_apply, ← he]
    exact (i q.out).symm_apply_apply _
  refine X.mem_periodSpan_of_subgroup (BdR.action i) H (BdR.base (i.comp f)).toMonoidHom
    ?_ ?_ x ?_
  · rintro a _ ⟨g', rfl⟩
    exact BdR.base_fixed a g'
  · intro g hg
    obtain ⟨a, ha⟩ := not_forall.mp (mt (mem g) hg)
    refine ⟨a, isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ?_)⟩
    change algebraMap (QpBar p) (BdR p) a ≠ i g • algebraMap (QpBar p) _ a
    rw [BdR.smul_bar]
    exact fun e => ha ((algebraMap (QpBar p) (BdR p)).injective e.symm)
  · rintro _ ⟨g', rfl⟩; exact hx g'

theorem dRAdmissible_of_comp (hi : Function.Injective i) (ho : IsOpen (Set.range (i.comp f)))
    {X : FRep E G} (hx : (X.comp f).DRAdmissible (i.comp f)) :
    X.DRAdmissible i := by
  unfold DRAdmissible at *
  refine admissible_iff.mpr fun x => ?_
  induction x using hx.induction with
  | period _ _ hy => exact periodSpan_rmul _ (mem_dRSpan_comp hi ho hy)
  | add _ _ ih ih' => exact Submodule.add_mem _ ih ih'

end FRep
end OAI.NumberTheory.Langlands
