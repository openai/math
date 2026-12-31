module

public import OAI.NumberTheory.Langlands.AbsGal.Abs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.Ram.Relative
import OAI.Analysis.Langlands.NormedFieldIsometries
import Mathlib.FieldTheory.Galois.Profinite

/-!
# Absolute upper numbering and embeddings

For c positive, two embeddings into a fixed algebraic closure
lie in the same orbit under absolute upper at c−1 iff
their contact is at least height(c). This is the quotient rule:
it gives the image on every finite Galois group.

We first express that the contact threshold is preserved by
restriction and can be lifted, via the clipped fiber lemma.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Analysis.Langlands

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]
variable {K L}

section

variable {M : Type} [NontriviallyNormedField M] [LocalFld M] [IsUltrametricDist M]
  [Algebra K M] [NormSMulClass K M]

lemma lift_cost
    {N : Type} [NormedField N] [IsUltrametricDist N] [Algebra K N] [NormSMulClass K N]
    [IsAlgClosed N]
    (j : L →ₐ[K] M) (f : M →ₐ[K] N) (i : L →ₐ[K] N)
    {c : ℝ} (hc : 0 ≤ c) :
    ↑(height K L c) ≤ pair K (f.comp j) i ↔
      ∃ g : M →ₐ[K] N, g.comp j = i ∧ ↑(height K M c) ≤ pair K f g := by
  classical
  let := normedAlgebraOfIsometry j.toRingHom (emb_isometry j)
  have : IsScalarTower K L M := .of_algebraMap_eq fun a => (j.commutes a).symm
  have := LocalFld.finiteDimensional K M
  have hx : -1 ≤ psi K M (c - 1) := by
    rw [← (phi K M).le_iff_le, phi_psi, phi_of_nonpos K M (by norm_num)]
    linarith
  have h := (clipped_fiber L f i hx).2
  have hy : relative L M (psi K M (c - 1)) = psi K L (c - 1) := by
    rw [← phi_relative, ← psi_trans K L M, phi_psi]
  rw [hy] at h
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩; exact ⟨_, g.prop, hg⟩
  · rintro ⟨g, e, hg⟩; exact ⟨⟨g, e⟩, hg⟩

end

private def good (f : L →ₐ[K] AlgClosure K) (c : ℝ) (σ : AbsGal K) : Prop :=
  ↑(height K L c) ≤ pair K f (σ.toAlgHom.comp f)

private lemma good_restrict
    {M : Type} [NontriviallyNormedField M] [LocalFld M] [IsUltrametricDist M]
    [Algebra K M] [NormSMulClass K M]
    (j : L →ₐ[K] M) (f : M →ₐ[K] AlgClosure K) {c : ℝ} (hc : 0 < c)
    (σ : AbsGal K) (h : good f c σ) : good (f.comp j) c σ :=
  (lift_cost j f _ hc.le).mpr ⟨_, rfl, h⟩

private abbrev FG (K : Type) [Field K] := FiniteGaloisIntermediateField K (AlgClosure K)

private lemma good_iff (E : FG K) {c : ℝ} (hc : 0 < c) (σ : AbsGal K) :
    good E.toIntermediateField.val c σ ↔ σ.restrictNormal E ∈ upper K E (c - 1) := by
  rw [mem_upper_cost _ _ _ hc, contact]
  let f := E.toIntermediateField.val
  have e : f ∘ σ.restrictNormal E = ⇑(σ.toAlgHom.comp f) :=
    funext (σ.restrictNormal_commutes E)
  rw [← pair_comp_isometry _ _ _ (emb_isometry f), e, pair_comm]
  rfl

omit [IsUltrametricDist L] in
private lemma envelope (f : L →ₐ[K] AlgClosure K) :
    ∃ E : FG K, ∀ x, f x ∈ E.toIntermediateField := by
  have := LocalFld.finiteDimensional K L
  let F := f.fieldRange
  have : FiniteDimensional K F := Module.Finite.equiv f.equivFieldRange.toLinearEquiv
  let E : FG K := {
    IntermediateField.normalClosure K F (AlgClosure K) with
    finiteDimensional := normalClosure.is_finiteDimensional ..
    isGalois := IsGalois.normalClosure .. }
  exact ⟨E, fun x => IntermediateField.le_normalClosure F ⟨x, rfl⟩⟩

lemma pair_of_upper (f : L →ₐ[K] AlgClosure K) {c : ℝ} (hc : 0 < c)
    {σ : AbsGal K} (h : σ ∈ AbsGal.upper K (c - 1)) :
    ↑(height K L c) ≤ pair K f (σ.toAlgHom.comp f) := by
  obtain ⟨E, he⟩ := envelope f
  let j : L →ₐ[K] E := f.codRestrict _ he
  exact good_restrict j E.toIntermediateField.val hc σ ((good_iff E hc σ).mpr
    ((AbsGal.mem_upper ..).mp h E))

theorem height_le_pair (f g : L →ₐ[K] AlgClosure K) {c : ℝ} (hc : 0 < c) :
    ↑(height K L c) ≤ pair K f g ↔
      ∃ σ ∈ AbsGal.upper K (c - 1), σ.toAlgHom.comp f = g := by
  refine ⟨fun h => ?_, by rintro ⟨σ, hs, rfl⟩; exact pair_of_upper f hc hs⟩
  let T (E : FG K) : Set (AbsGal K) :=
    {σ | good E.toIntermediateField.val c σ ∧ σ.toAlgHom.comp f = g}
  have ht : Antitone T := by
    rintro E F hEF σ ⟨hs, he⟩
    let j : E →ₐ[K] F := IntermediateField.inclusion hEF
    exact ⟨good_restrict j _ hc σ hs, he⟩
  have htcl (E) : IsClosed (T E) := by
    apply IsClosed.inter
    · change IsClosed {σ | good E.toIntermediateField.val c σ}
      simp_rw [good_iff _ hc]
      have hcl : IsClosed (upper K E (c - 1) : Set Gal(E/K)) :=
        (Set.toFinite _).isClosed
      exact hcl.preimage (InfiniteGalois.restrictNormalHom_continuous E.toIntermediateField)
    · change IsClosed {σ : AbsGal K | σ.toAlgHom.comp f = g}
      simp_rw [DFunLike.ext_iff, Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_eq
        (continuous_id.smul (continuous_const (y := f x))) continuous_const
  obtain ⟨E, he⟩ := envelope f
  have htn (D) : (T D).Nonempty := by
    let F : FG K := E ⊔ D
    have hle : E.toIntermediateField ≤ F.toIntermediateField :=
      (show E ≤ F from le_sup_left)
    let j : L →ₐ[K] F := f.codRestrict _ fun x => hle (he x)
    let i := F.toIntermediateField.val
    obtain ⟨k, hk, hpair⟩ := (lift_cost j i g hc.le).mp h
    let σ : AbsGal K := AlgEquiv.ofBijective (k.liftNormal (AlgClosure K))
      (AlgHom.normal_bijective _ _ _ _)
    have hs : σ.toAlgHom.comp i = k := AlgHom.ext fun x => k.liftNormal_commutes _ x
    have htF : σ ∈ T F := by
      rw [← hs] at hk hpair
      exact ⟨hpair, hk⟩
    exact ⟨σ, ht (show D ≤ F from le_sup_right) htF⟩
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T ht.directed_ge htn (fun E => (htcl E).isCompact) htcl
  rw [Set.mem_iInter] at hσ
  exact ⟨σ, (AbsGal.mem_upper ..).mpr fun D => (good_iff D hc σ).mp (hσ D).1, (hσ E).2⟩

theorem map_upper_of_emb (f : L →ₐ[K] AlgClosure K) (res : AbsGal K →* Gal(L/K))
    (hres : ∀ σ x, f (res σ x) = σ (f x)) (r : ℝ) :
    (AbsGal.upper K r).map res = upper K L r := by
  have aux (c : ℝ) (hc : 0 < c) :
      (AbsGal.upper K (c - 1)).map res = upper K L (c - 1) := by
    ext τ
    rw [mem_upper_cost _ _ _ hc, contact,
      ← pair_comp_isometry _ _ _ (emb_isometry f), pair_comm]
    change _ ↔ ↑(height K L c) ≤ pair K f (f.comp τ.toAlgHom)
    rw [height_le_pair _ _ hc]
    apply exists_congr
    intro σ
    refine and_congr_right' ⟨fun h => AlgHom.ext fun x => ?_,
      fun h => AlgEquiv.ext fun x => ?_⟩
    · change σ (f x) = f (τ x)
      rw [← hres, h]
    · apply f.injective
      change f _ = f _
      rw [hres]
      have := DFunLike.congr_fun h x
      exact this
  rcases le_total 0 r with h | h
  · simpa using aux (r+1) (by linarith)
  · rw [AbsGal.upper_of_nonpos K h, upper_of_nonpos K L h]
    simpa using aux 1 zero_lt_one

variable (K L)
  [Algebra L (AlgClosure K)] [IsScalarTower K L (AlgClosure K)] [Normal K L]

theorem map_upper (r : ℝ) :
    (AbsGal.upper K r).map (AlgEquiv.restrictNormalHom L) = upper K L r :=
  map_upper_of_emb (IsScalarTower.toAlgHom K L _) _
    (fun σ x => σ.restrictNormal_commutes L x) r

end OAI.NumberTheory.Langlands.Ram
