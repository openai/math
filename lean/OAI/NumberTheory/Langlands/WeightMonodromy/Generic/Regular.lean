module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Monodromy
public import OAI.NumberTheory.Langlands.TranslatesDefs
import OAI.NumberTheory.Langlands.TranslatesOps
import OAI.NumberTheory.Langlands.TranslatesScalar

/-!
# Regular functions with coefficients, and their translates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open LAG Submodule

variable {k K G : Type} [Field k] [Field K] [Algebra k K] [Coord k G] {c : G → K}

theorem regular_proj (h : c ∈ regularSpace k K G) (d : K →ₗ[k] k) :
    Regular k (fun g => d (c g)) := by
  induction h using span_induction generalizing d with
  | mem _ hx =>
    obtain ⟨g,hg,rfl⟩ := hx
    simpa only [Function.comp_apply,Algebra.algebraMap_eq_smul_one,_root_.map_smul,smul_eq_mul]
      using hg.mul (regular_const (y:=d 1))
  | zero => exact regular_const (k:=k) (X:=G) (y:=d 0)
  | add _ _ _ _ ih jh =>
    simp only [Pi.add_apply,map_add]
    exact (ih d).add (jh d)
  | smul a _ _ ih => exact ih (d.comp (LinearMap.mulLeft k a))

theorem regular_zClosure (h : c ∈ regularSpace k K G)
    {s : Set G} (h0 : ∀ g ∈ s, c g = 0) {x} (hx : x ∈ zClosure k s) :
    c x = 0 := by
  by_contra hn
  obtain ⟨d,eq⟩ := Module.Projective.exists_dual_eq_one k hn
  have z := mem_zClosure_iff.mp hx _ (regular_proj h d) (fun g hg => by rw [h0 g hg,map_zero])
  simp [eq] at z

theorem continuous_regular [TopologicalSpace k] [TopologicalSpace K]
    [IsTopologicalRing K] [TopologicalSpace G] [CompatibleTopology k G]
    (h : c ∈ regularSpace k K G) (cont : Continuous (algebraMap k K)) :
    Continuous c := by
  induction h using span_induction with
  | mem _ hx =>
    obtain ⟨g,hg,rfl⟩ := hx
    exact cont.comp hg.continuous_scalar
  | zero => exact continuous_const
  | add _ _ _ _ ih jh => exact ih.add jh
  | smul a _ _ ih => exact continuous_const.mul ih

private theorem rows_fg {A : Type} {m : G × G → k}
    (hm : Regular k m) (f : A → G) :
    ∃ S : Submodule k (A → k), FiniteDimensional k S ∧
      ∀ y, (fun a => m (f a,y)) ∈ S := by
  have h := hm.mem
  change m ∈ Subalgebra.toSubmodule
      ((coord k G).map (precomp k Prod.fst) ⊔ (coord k G).map (precomp k Prod.snd)) at h
  rw [← Subalgebra.mul_toSubmodule] at h
  clear hm
  refine Submodule.mul_induction_on h ?_ ?_
  · rintro _ ⟨g,-,rfl⟩ _ ⟨j,-,rfl⟩
    refine ⟨k ∙ (g ∘ f),by infer_instance,fun y =>
      mem_span_singleton.mpr ⟨j y,funext fun a => mul_comm _ _⟩⟩
  · rintro u v ⟨S,hs,hu⟩ ⟨T,ht,hv⟩
    exact ⟨S ⊔ T,inferInstance,fun y => add_mem_sup (hu y) (hv y)⟩

variable {A : Type} [Group A] [Group G] [RegularGroup k G]

theorem finite_regular (h : c ∈ regularSpace k K G) (f : A →* G) :
    FiniteTranslates (c ∘ f) := by
  induction h using span_induction with
  | mem _ hx =>
    obtain ⟨g,hg,rfl⟩ := hx
    suffices ht : FiniteTranslates (g ∘ f) from ht.map _
    obtain ⟨S,hS,mem⟩ := rows_fg (hg.comp (regular_fst.mul regular_snd)) f
    have le : translateSpan (g ∘ f) ≤ S := by
      refine translateSpan_le.mpr fun a => ?_
      convert mem (f a) using 1
      ext
      simp [rightTranslate_apply]
    exact FiniteDimensional.of_injective _ (Submodule.inclusion_injective le)
  | zero => exact FiniteTranslates.zero
  | add _ _ _ _ ih jh => exact ih.add jh
  | smul a _ _ ih => exact ih.smul _

theorem right_regular (h : c ∈ regularSpace k K G) (a : G) :
    rightTranslate a c ∈ regularSpace k K G := by
  induction h using span_induction with
  | mem _ hx =>
    obtain ⟨g,hg,rfl⟩ := hx
    exact subset_span ⟨_,hg.comp (regular_id.mul (regular_const (y:=a))),rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ih jh => rw [map_add]; exact add_mem ih jh
  | smul a _ _ ih => rw [_root_.map_smul]; exact smul_mem _ _ ih

theorem span_regular (h : c ∈ regularSpace k K G) {f : A →* G} {r}
    (hr : r ∈ translateSpan (c ∘ f)) :
    ∃ d ∈ regularSpace k K G, d ∘ f = r := by
  induction hr using span_induction with
  | mem _ hm =>
    obtain ⟨a,rfl⟩ := hm
    exact ⟨_,right_regular h (f a),by ext; simp [rightTranslate_apply]⟩
  | zero => exact ⟨0,zero_mem _,rfl⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨_,hx,rfl⟩ := ih
    obtain ⟨_,hy,rfl⟩ := jh
    exact ⟨_,add_mem hx hy,rfl⟩
  | smul a _ _ ih =>
    obtain ⟨_,hx,rfl⟩ := ih
    exact ⟨_,smul_mem _ a hx,rfl⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
