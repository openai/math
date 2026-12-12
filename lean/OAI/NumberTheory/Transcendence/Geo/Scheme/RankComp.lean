module

public import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
import OAI.NumberTheory.Transcendence.Geo.Ideal.Multiplicity
import OAI.NumberTheory.Transcendence.Geo.PD.Equations
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Multiplicativity of rank under composition -/

public section

open CategoryTheory Limits
open scoped ENat

namespace AlgebraicGeometry.Scheme.Hom

universe u
variable {X Y Z : Scheme.{u}}

open IdealSheafData

variable (f : X ⟶ Y) [Flat f] [IsFinite f]

omit [IsFinite f] in
private lemma length_pull_bot (x : X) :
    Module.length (X.Os x) (X.Os x) =
      Module.length (Y.Os (f x)) (Y.Os (f x)) *
      ((vanishingIdeal (TopologicalSpace.Closeds.closure {f x})).comap f).colength x := by
  rw [Module.length_eq_coheight, Module.length_eq_coheight]
  simpa [colength, Module.length_quotient] using colength_comap ⊥ f x

section

variable {K : Type u} [Field K]

omit [IsFinite f] in
private lemma length_split (i : Sp K ⟶ Y) [IsClosedImmersion i]
    (z : (pullback f i : Scheme)) :
    let x := (pullback.fst f i) z
    Module.length (X.Os x) (X.Os x) =
      Module.length (Y.Os (f x)) (Y.Os (f x)) *
      Module.length ((pullback f i).Os z) ((pullback f i).Os z) := by
  dsimp only
  rw [length_pull_bot f, ← colength_ker (pullback.fst f i),
    ker_of_closed_pullback (.of_hasPullback _ _), colength_comap i.ker,
    ← comp_apply, pullback.condition, comp_apply, colength_ker,
    length_os_sp, one_mul]

variable [IsAlgClosed K]

lemma sum_length_fiber (i : Sp K ⟶ Y) [IsClosedImmersion i] (k : Sp K)
    [Fintype {x : X // f x = i k}] :
    ∑ x : {x : X // f x = i k}, Module.length (X.Os x.val) (X.Os x.val) =
      Module.length (Y.Os (i k)) (Y.Os (i k)) * f.finrank (i k) := by
  have := finite_of_isFinite_field (pullback.snd f i)
  let := Fintype.ofFinite (pullback f i : Scheme)
  rw [← finrank_pullback_snd, finrank_field, Finset.mul_sum]
  have h z : f (pullback.fst f i z) = i k := by
    rw [← comp_apply, pullback.condition, comp_apply, Subsingleton.elim (pullback.snd f i z) k]
  let e : ↥(pullback f i : Scheme) → {x : X // f x = i k} :=
    fun z => ⟨_,h z⟩
  have hb : Function.Bijective e := by
    refine ⟨fun _ _ he => (pullback.fst f i).isEmbedding.injective
      (congrArg Subtype.val he), ?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨z,hz,-⟩ := Pullback.exists_preimage_pullback x k hx
    exact ⟨z,Subtype.ext hz⟩
  symm
  refine Fintype.sum_equiv (Equiv.ofBijective _ hb) _ _ fun z => ?_
  have hz := length_split f i z
  dsimp only at hz
  rw [h] at hz
  exact hz.symm

lemma finrank_comp_field (g : Y ⟶ Sp K) [IsFinite g] (k : Sp K) [Fintype Y] :
    ((f ≫ g).finrank k : ℕ∞) =
      ∑ y, Module.length (Y.Os y) (Y.Os y) * f.finrank y := by
  classical
  have := finite_of_isFinite_field (f ≫ g)
  have := discrete_of_isFinite_field g
  let := Fintype.ofFinite X
  rw [finrank_field, ← Fintype.sum_fiberwise f]
  refine Finset.sum_congr rfl fun y _ => ?_
  let i := pointOfClosedPoint g y (isClosed_discrete _)
  have : IsClosedImmersion (i ≫ g) := by rw [pointOfClosedPoint_comp]; infer_instance
  have : IsClosedImmersion i := .of_comp _ g
  rw [← show i (IsLocalRing.closedPoint K) = y from pointOfClosedPoint_apply ..]
  exact sum_length_fiber ..

end

lemma finrank_comp (g : Y ⟶ Z) [IsFinite g] [Flat g]
    (z : Z) {d : ℕ} (hf : ∀ y, g y = z → f.finrank y = d) :
    (f ≫ g).finrank z = g.finrank z * d := by
  obtain ⟨K, _, _, i, k, e⟩ : ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K)
      (i : Sp K ⟶ Z) (k : Sp K), i k = z :=
    ⟨AlgebraicClosure (Z.residueField z), inferInstance, inferInstance,
      Sp.map (algebraMap (Z.residueField z) _) ≫ Z.fromSpecResidueField z,
      IsLocalRing.closedPoint _, Z.fromSpecResidueField_apply z _⟩
  let j := pullback.fst g i
  let g' := pullback.snd g i
  let f' := pullback.snd f j
  have h y : f'.finrank y = d := by
    rw [finrank_pullback_snd]
    apply hf
    rw [← comp_apply, pullback.condition, comp_apply, Subsingleton.elim (g' y) k, e]
  have sq := (IsPullback.of_hasPullback f j).paste_vert (IsPullback.of_hasPullback g i)
  have := finite_of_isFinite_field g'
  let := Fintype.ofFinite (pullback g i : Scheme)
  have h' : ((f' ≫ g').finrank k : ℕ∞) = g'.finrank k * (d : ℕ∞) := by
    rw [finrank_comp_field, finrank_field g', Finset.sum_mul]
    simp_rw [h]
  rw [finrank_of_isPullback _ _ _ _ sq, finrank_pullback_snd, e] at h'
  exact_mod_cast h'

end AlgebraicGeometry.Scheme.Hom
