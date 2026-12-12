module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Comparison
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block
import OAI.NumberTheory.Transcendence.Groups.RSys.RegularBlock
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
import OAI.NumberTheory.Transcendence.Groups.Affine.Rational

/-!
# Translation subgroup from AI
-/

public section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

lemma ZClosed.mem_of_twist_independent {n K : Type} [Field K] [Algebra K ℂ]
    {s : Set (n → ℂ)} (hs : ZClosed s) {x : n → ℂ} (hx : AlgebraicIndependent K x)
    (h : ∀ σ, Fixes σ K → twist σ x ∈ s) (y : n → ℂ) : y ∈ s := by
  have hy : y ∈ zClosureOver K {x} := by
    rw [zInducing_id.mem_zClosureOver_iff_polynomial equivariantOver_id]
    intro p hp
    rw [algebraicIndependent_iff.mp hx p (hp x rfl), map_zero]
  refine zClosure_minimal ?_ hs hy
  refine Set.iUnion₂_subset (fun σ hσ => ?_)
  rintro _ ⟨_,rfl,rfl⟩
  exact h σ hσ

variable {n : Type} [DecidableEq n] [Fintype n]

lemma regular_glTranslation : Regular (glTranslation (n := n)) := by
  have h : Regular (fun u : n → ℂ => (glTranslation u).val) := by
    apply regular_matrix
    rintro (i|i) (j|j)
    · exact regular_const
    · exact regular_apply i
    · exact regular_const
    · exact regular_const
  refine regular_units_iff.mpr ⟨h, ?_⟩
  simp_rw [glTranslation_inverse]
  exact h.comp regular_id.neg

namespace RSys

variable {I : Type*} {K : IntermediateField qbar ℂ}

lemma jump_eq_one_of_field {X : RSys qbar I n} (hX : matrixField qbar X.P ≤ K)
    {σ : GalC} (hσ : Fixes σ K) : X.jump σ = 1 := by
  have e : twist σ X.P = X.P :=
    Units.ext (Matrix.ext fun i j => hσ ⟨_, matrixField_le_iff.mp hX i j⟩)
  rw [jump, e, inv_mul_cancel]

variable {J : Type} [Fintype J] [DecidableEq J] {d : J → Type}
  [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)]

lemma jump_of_glBlock {L : IntermediateField ℚ ℂ}
    {E : ∀ j, RSys L I (d j)} {Y : RSys L I (Σ j, d j)}
    (hY : Y.P = glBlock (fun j => (E j).P)) (σ : GalC) :
    Y.jump σ = glBlock (fun j => (E j).jump σ) := by
  have tw (x : ∀ j, GL (d j) ℂ) :
      twist σ (glBlock x) = glBlock (fun j => twist σ (x j)) :=
    map_glBlock σ.toRingHom x
  rw [jump, hY, ← map_inv, tw, ← map_mul]
  rfl

lemma centered_translations {V : ∀ j, RSys qbar I (d j)} {u : ∀ j, d j → ℂ}
    (hu : AlgebraicIndependent K (fun i : Σ j, d j => u i.1 i.2))
    (hV : ∀ j, matrixField qbar (V j).P ≤ K)
    {X : RSys qbar I n} (hX : matrixField qbar X.P ≤ K)
    {Y : RSys qbar I (Σ j, d j ⊕ Unit)}
    (hY : Y.P = glBlock (fun j => ((V j).centeredExtension (u j)).P))
    (x : ∀ j, d j → ℂ) :
    glSum (1, glBlock (fun j => glTranslation (x j))) ∈ (X.sum Y).group := by
  let f (y : (Σ j, d j) → ℂ) :=
    glSum ((1 : GL n ℂ), glBlock (fun j => glTranslation (u j - fun i => y ⟨j,i⟩)))
  have hf : Regular f :=
    regular_glSum.comp' (regular_const.prodMk (regular_glBlock.comp'
      (regular_pi fun _ => regular_glTranslation.comp'
        (regular_const.sub (regular_pi fun _ => regular_apply _)))))
  have hs := (X.sum Y).zClosed_group.preimage hf
  let y (i : Σ j, d j) := (u i.1 - x i.1) i.2
  suffices h : f y ∈ (X.sum Y).group by
    change glSum (1, glBlock (fun j => glTranslation (u j - (u j - x j)))) ∈ _ at h
    simpa only [sub_sub_cancel] using h
  refine hs.mem_of_twist_independent hu ?_ y
  intro σ hσ
  have hq : Fixes σ qbar := fun z => hσ ⟨_, K.algebraMap_mem z⟩
  have e (j) :
      ((V j).centeredExtension (u j)).jump σ =
        glTranslation (u j - twist σ (u j)) := by
    rw [centeredExtension, affineExtension_jump, jump_eq_one_of_field (hV j) hσ,
      Units.val_one, one_mulVec]
    rfl
  have h := (X.sum Y).jump_mem_group hq
  rw [sum_jump, jump_eq_one_of_field hX hσ, jump_of_glBlock hY] at h
  simp_rw [e] at h
  exact h

end RSys
end OAI.NumberTheory.Transcendence.Groups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Environment

open Groups

lemma translations {arith : RSys.Pred ⊥ HT} {geom : RSys.Pred qbar HT}
    (h : Environment arith geom)
    {K : IntermediateField qbar ℂ}
    (hK : ∀ m D, RSys.IsVelocityCut geom (wt m) D → K ≤ D.constField)
    {J : Type} [Fintype J] [DecidableEq J] {o : J → Orbit} {k : J → ℕ}
    {p : ∀ j, Packet (o j) (k j)}
    (hp : ∀ j, geom (p j).E)
    (hi : Function.Injective fun j => (o j, k j))
    (hV : ∀ j, matrixField qbar (p j).V.P ≤ K)
    {n : Type} [DecidableEq n] [Fintype n] {X : HSys n}
    (hX : matrixField qbar X.P ≤ K)
    {Y : HSys (Σ j, (o j).ExtAx)}
    (hY : Y.P = glBlock (fun j => (p j).E.P))
    (x : ∀ j, (o j).Ax → ℂ) :
    glSum (1, glBlock (fun j => glTranslation (x j))) ∈ (X.sum Y).group := by
  refine RSys.centered_translations ?_ hV hX hY x
  refine CDer.algebraicIndependent (fun v => ?_)
  obtain ⟨D,hk,hD⟩ := h.assign hK hp hi (fun j i => v ⟨j,i⟩)
  exact ⟨D,hk,fun i => congrFun (RSys.translation_derivative (hD i.1)) i.2⟩

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Environment
