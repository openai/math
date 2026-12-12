module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffBlueprint

/-!
# Effectively finding paths witnessing span
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm

open AlgebraicGeometry CategoryTheory Matrix
open Effective Deep Groups Measurement Cell Trellis
local notation "cc" => algebraMap ℚ ℂ

open Curves Curves.Kernel
open scoped KZScope

section
variable {K J n : Type} [Field K] [Fintype n]

omit [Fintype n] in
private lemma list_test (f : J → n → K) (l : List J) :
    Submodule.span K (f '' {p | p ∈ l}) = ⊤ ↔
    Function.Surjective (of (fun i j => f (l.get j) i)).mulVec := by
  change _ ↔ Function.Surjective (of (fun i j => f (l.get j) i)).mulVecLin
  rw [← LinearMap.range_eq_top (f := (of (fun i j => f (l.get j) i)).mulVecLin),
      Matrix.range_mulVecLin]
  have e : f '' {p | p ∈ l} = Set.range (fun j => f (l.get j)) := by
    ext v
    constructor
    · rintro ⟨x,h,rfl⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
      exact ⟨_,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_, List.get_mem ..,rfl⟩
  rw [e]
  rfl

private lemma finite_list_span (f : J → n → K)
    (h : Submodule.span K (Set.range f) = ⊤) :
    ∃ s : List J, ∀ t : List J, s ⊆ t → Submodule.span K (f '' {p | p ∈ t}) = ⊤ := by
  classical
  have hg : (Submodule.span K (Set.range f)).FG := h ▸ Module.Finite.fg_top
  obtain ⟨a,r,g⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hg
  choose j e using show ∀ x : a, ∃ i, f i = x from fun x => r x.prop
  refine ⟨Finset.univ.toList.map j, fun t ht => top_unique ?_⟩
  rw [← h, g]
  exact Submodule.span_mono fun x hx => ⟨j ⟨x,hx⟩, ht (by simp), e _⟩

end

variable [ESABase] [CarrierClaim]

lemma loops [LineAPI] (B : L.Base) (γ : B.Loop) : Can (getE γ) := by
  have h : Can (enumerate B.Loop) := by
    have : Eff B := Can.of_enumerate enum_base B
    eff
  exact h.of_enumerate γ

variable (pp : PP) [SysKit pp] [GeoSpaceTools]
include pp

lemma paths : Can (INPUT (B : L.Base) (n F I : EFI) (M : Front B n F I),
    ALL _ : M.Spans, pathList M) := by
  have ht : Eff (2 * (Real.pi : ℂ) * Complex.I) := by
    change Eff ((GeoSpace.tate pp).val.P () ())
    eff
  eff_intro B n F I M h
  unfold pathList
  eff_search
  · obtain ⟨r,hr⟩ := finite_list_span _ h.readers
    obtain ⟨w,hw⟩ := finite_list_span _ h.writers
    exact ⟨r ++ w, hr _ (List.subset_append_left _ _), hw _ (List.subset_append_right _ _)⟩
  · eff
  · simp_rw [list_test]
    unfold Front.readMove Front.writeMove Front.writeC
    eff

end OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm
