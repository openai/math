module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

namespace OAI.NumberTheory.Langlands.IsLocallyConstant
open _root_.IsLocallyConstant
open Langlands
open Set

variable {X Y G Z : Type*}

lemma curry [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {f : X × Y → Z} (hf : IsLocallyConstant f) :
    IsLocallyConstant (fun x y => f (x, y)) := by
  rw [iff_exists_open]
  intro x
  have hn : IsOpen {p | f p = f (x, p.2)} :=
    (hf.prodMk (hf.comp_continuous (continuous_const.prodMk continuous_snd)))
      {p : Z × Z | p.1 = p.2}
  have hs : {x} ×ˢ (univ : Set Y) ⊆ {p | f p = f (x, p.2)} := by
    rintro ⟨x', y⟩ ⟨hx, _⟩
    change x' = x at hx
    subst x'
    rfl
  obtain ⟨u, v, hu, _, hx, hv, he⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hn hs
  exact ⟨u, hu, hx rfl, fun _ hx' => funext fun y =>
    he (mk_mem_prod hx' (hv (mem_univ y)))⟩

variable [Group G] [TopologicalSpace G] [ContinuousMul G] [CompactSpace G]

lemma mul_left {f : G → Z} (hf : IsLocallyConstant f) :
    IsLocallyConstant (fun g x => f (g * x)) :=
  (hf.comp_continuous continuous_mul).curry

lemma mul_right {f : G → Z} (hf : IsLocallyConstant f) :
    IsLocallyConstant (fun g x => f (x * g)) :=
  (hf.comp_continuous (continuous_snd.mul continuous_fst)).curry

/-- Locally constant functions on a compact group admit an open normal
subgroup giving translation invariance on both sides. -/
lemma exists_normal_translate {f : G → Z} (hf : IsLocallyConstant f) :
    ∃ H : OpenSubgroup G, H.toSubgroup.Normal ∧
      ∀ g ∈ H, ∀ x, f (g * x) = f x ∧ f (x * g) = f x := by
  let H : Subgroup G := {
    carrier := {g | ∀ a b, f (a * g * b) = f (a * b)}
    one_mem' := by simp
    mul_mem' := by
      intro g h hg hh a b
      rw [← mul_assoc a g h, hh, hg]
    inv_mem' := by
      intro g hg a b
      simpa using (hg (a * g⁻¹) b).symm
  }
  have hn : H.Normal := by
    constructor
    intro g hg x a b
    simpa [mul_assoc] using hg (a*x) (x⁻¹*b)
  have ho : IsOpen (H : Set G) := by
    apply H.isOpen_of_mem_nhds (g := 1)
    filter_upwards [hf.mul_left.mul_right.eventually_eq 1] with g hg
    intro a b
    simpa using congrFun (congrFun hg a) b
  refine ⟨⟨H, ho⟩, hn, fun g hg x => ⟨?_, ?_⟩⟩
  · simpa using hg 1 x
  · simpa using hg x 1

end OAI.NumberTheory.Langlands.IsLocallyConstant
