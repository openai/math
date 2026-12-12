module

public import OAI.NumberTheory.Transcendence.Arith.Relative

/-!
# Lifts of field embeddings and conjugation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {K L M : IntermediateField ℚ ℂ}
  [Algebra.IsAlgebraic ℚ K] [Algebra.IsAlgebraic ℚ L] [Algebra.IsAlgebraic ℚ M]

/-- Extend a field embedding to an automorphism of our fixed algebraic closure. -/
def GalLift (g : GQ) (i : K →+* L) : Prop :=
  ∀ x, inclAlg L (i x) = g (inclAlg K x)

lemma exists_galLift (i : K →+* L) : ∃ g, GalLift g i := by
  let := qbAlg K
  let := qbAlg L
  let j : K →ₐ[ℚ] L := { i with commutes' := fun _ => by simp }
  exact ⟨AlgEquiv.ofBijective (j.liftNormal qbar) (AlgHom.normal_bijective ..),
    fun x => (j.liftNormal_commutes qbar x).symm⟩

namespace GalLift

variable {g g' : GQ} {i : K →+* L}

lemma one (h : K ≤ L) : GalLift 1 (inc h) := fun _ => rfl

lemma incl_iff (h : K ≤ L) : GalLift g (inc h) ↔ g ∈ GK K := by
  rw [mem_GK_iff_alg]
  exact forall_congr' fun _ => eq_comm

lemma restrictRel (h : K ≤ L) [(GKrel K L).Normal] (g : GK K) :
    GalLift (g : GQ) (OAI.NumberTheory.Transcendence.restrictRel h g : L →+* L) :=
  inclAlg_restrictRel h g

lemma mul {j : L →+* M} (h' : GalLift g' j) (h : GalLift g i) :
    GalLift (g' * g) (j.comp i) := by
  intro x
  rw [RingHom.comp_apply, h', h]
  rfl

lemma symm {e : K ≃+* L} (h : GalLift g e.toRingHom) :
    GalLift g⁻¹ e.symm.toRingHom := by
  intro x
  apply g.injective
  rw [← h]
  simp

lemma iff_mem (h : GalLift g i) : GalLift g' i ↔ g⁻¹ * g' ∈ GK K := by
  rw [mem_GK_iff_alg]
  unfold GalLift
  simp_rw [show ∀ x, inclAlg L (i x) = _ from h]
  exact forall_congr' fun _ => eq_comm.trans (g.symm.injective.eq_iff.symm.trans (by simp))

lemma pull_mem (h : GalLift g i) (σ : GK L) :
    g⁻¹ * (σ : GQ) * g ∈ GK K := by
  rw [mul_assoc, ← h.iff_mem]
  exact ((incl_iff (le_refl L)).mpr σ.prop).mul h

/-- Pullback on the Galois group. -/
def pull (h : GalLift g i) : GK L →ₜ* GK K where
  toFun σ := ⟨_, h.pull_mem σ⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := by fun_prop

@[simp] lemma coe_pull (h : GalLift g i) (σ : GK L) :
    (h.pull σ : GQ) = g⁻¹ * σ * g := rfl

lemma pull_injective (h : GalLift g i) : Function.Injective h.pull := by
  intro _ _ h
  apply Subtype.ext
  simpa using congrArg Subtype.val h

lemma pull_one (h : K ≤ L) (σ : GK L) :
    (one h).pull σ = Subgroup.inclusion (GK_antitone h) σ :=
  Subtype.ext (by simp)

lemma pull_mul {j : L →+* M} (h' : GalLift g' j) (h : GalLift g i) (σ : GK M) :
    (h'.mul h).pull σ = h.pull (h'.pull σ) :=
  Subtype.ext (by simp [mul_assoc])

lemma pull_symm {e : K ≃+* L} (h : GalLift g e.toRingHom) (σ : GK K) :
    h.pull (h.symm.pull σ) = σ :=
  Subtype.ext (by simp [mul_assoc])

lemma exists_conj_pull (h : GalLift g i) (h' : GalLift g' i) :
    ∃ τ, ∀ σ, h'.pull σ = τ⁻¹ * h.pull σ * τ := by
  refine ⟨⟨_, h.iff_mem.mp h'⟩, fun σ => Subtype.ext ?_⟩
  simp [mul_assoc]

end GalLift
end OAI.NumberTheory.Transcendence
