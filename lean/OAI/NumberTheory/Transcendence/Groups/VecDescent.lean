module

public import OAI.NumberTheory.Transcendence.Groups.VecSpan
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-!
# Descent of coordinate subspaces

`DefinedOver` iff obtained by `vecSpan`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups
open Matrix

variable {n : Type}
variable {K : Type} [Field K]

section
variable [Algebra K ℂ]

lemma isRationalPoint_vec_iff {v : n → ℂ} :
    IsRationalPoint K v ↔ ∃ w : n → K, vecMap (algebraMap K ℂ) w = v := by
  simp only [isRationalPoint_pi_iff, isRationalPoint_iff, Set.mem_range]
  rw [Classical.skolem]
  exact exists_congr fun _ => funext_iff.symm

lemma isRationalPoint_vecMap (v : n → K) :
    IsRationalPoint K (vecMap (algebraMap K ℂ) v) :=
  isRationalPoint_vec_iff.mpr ⟨_, rfl⟩

lemma definedOver_vecSpan (W : Submodule K (n → K)) :
    DefinedOver K (SetLike.coe (vecSpan (algebraMap K ℂ) W)) := by
  rw [vecSpan_eq_span]
  apply DefinedOver.sub_span
  apply DefinedOver.of_isRationalPoint
  rintro _ ⟨v, _, rfl⟩
  exact isRationalPoint_vecMap v

variable [Finite n] {S : Submodule ℂ (n → ℂ)}

lemma DefinedOver.vecSpan_vecLift (h : DefinedOver K (SetLike.coe S)) :
    vecSpan (algebraMap K ℂ) (vecLift (algebraMap K ℂ) S) = S := by
  let := Fintype.ofFinite n
  refine le_antisymm (vecSpan_vecLift_le ..) (h.le_of_rat ?_)
  intro v hv hr
  obtain ⟨w, rfl⟩ := isRationalPoint_vec_iff.mp hr
  exact mem_vecSpan_of_mem _ hv

lemma definedOver_iff_vecSpan_vecLift :
    DefinedOver K (SetLike.coe S) ↔
      vecSpan (algebraMap K ℂ) (vecLift (algebraMap K ℂ) S) = S := by
  refine ⟨DefinedOver.vecSpan_vecLift, fun h => ?_⟩
  rw [← h]
  exact definedOver_vecSpan _

lemma definedOver_iff_exists_vecSpan :
    DefinedOver K (SetLike.coe S) ↔ ∃ W, vecSpan (algebraMap K ℂ) W = S :=
  ⟨fun h => ⟨_, h.vecSpan_vecLift⟩, by rintro ⟨W, rfl⟩; exact definedOver_vecSpan W⟩

end

lemma vecSpan_eq_twistSub (σ : GalC) (S : Submodule ℂ (n → ℂ)) :
    vecSpan σ.toRingHom S = twistSub σ S := by
  rw [vecSpan_eq_span]
  have him : (fun v => σ.toRingHom ∘ v) '' SetLike.coe S = (twistSub σ S : Set (n → ℂ)) :=
    (coe_twistSub ..).symm
  rw [him, Submodule.span_eq]

lemma twistSub_vecSpan (σ : GalC) (i : K →+* ℂ) (W : Submodule K (n → K)) :
    twistSub σ (vecSpan i W) = vecSpan (σ.toRingHom.comp i) W := by
  rw [← vecSpan_eq_twistSub, vecSpan_vecSpan]

lemma vecSpan_dotPerp {L : Type} [Field L] [Fintype n]
    (i : K →+* L) (W : Submodule K (n → K)) :
    vecSpan i (dotPerp W) = dotPerp (vecSpan i W) := by
  obtain ⟨A, _, hA⟩ := exists_minj_range W (Fintype.card_fin _).symm
  rw [← hA, vecSpan_range, dotPerp_range, dotPerp_range, vecSpan_ker]
  rfl

end OAI.NumberTheory.Transcendence.Groups
