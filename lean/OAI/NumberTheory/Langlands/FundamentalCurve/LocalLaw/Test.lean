module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Edges
public import Mathlib.Topology.UrysohnsLemma

/-!
# Continuous compactly supported tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {U V : Set X} {f g : X → ℝ}

namespace TestOn

lemma compact (hf : TestOn U f) : IsCompact (tsupport f) := hf.hasCompactSupport

lemma mono (hf : TestOn U f) (h : U ⊆ V) : TestOn V f :=
  ⟨hf.continuous,hf.compact,hf.support.trans h⟩

lemma mem (hf : TestOn U f) {x : X} (hx : f x ≠ 0) : x ∈ U :=
  hf.support (subset_tsupport _ hx)

lemma of_compact [T2Space X] {K : Set X} (cf : Continuous f) (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : ∀ x, f x ≠ 0 → x ∈ K) : TestOn U f :=
  ⟨cf, HasCompactSupport.of_support_subset_isCompact hK (fun x => hf x),
    (closure_minimal (show Function.support f ⊆ K from fun x => hf x) hK.isClosed).trans hKU⟩

lemma zero : TestOn U (fun _ => 0) := ⟨continuous_const, by simp [HasCompactSupport], by simp⟩

lemma add (hf : TestOn U f) (hg : TestOn U g) : TestOn U (fun x => f x + g x) :=
  ⟨hf.continuous.add hg.continuous, hf.hasCompactSupport.add hg.hasCompactSupport,
    (tsupport_add f g).trans (union_subset hf.support hg.support)⟩

lemma of_subset (hf : TestOn U f) (cg : Continuous g) (h : tsupport g ⊆ tsupport f) :
    TestOn U g :=
  ⟨cg, hf.compact.of_isClosed_subset (isClosed_tsupport _) h, h.trans hf.support⟩

lemma comp_left (hf : TestOn U f) {p : ℝ → ℝ} (cp : Continuous p) (hp : p 0 = 0) :
    TestOn U (fun x => p (f x)) :=
  hf.of_subset (cp.comp hf.continuous) (tsupport_comp_subset hp f)

lemma neg (hf : TestOn U f) : TestOn U (fun x => -f x) :=
  hf.comp_left continuous_neg neg_zero

lemma sub (hf : TestOn U f) (hg : TestOn U g) : TestOn U (fun x => f x - g x) :=
  hf.add hg.neg

lemma pos (hf : TestOn U f) : NTest U (fun x => max (f x) 0) :=
  ⟨hf.comp_left (continuous_id.max continuous_const) (max_self _), fun _ => le_max_right ..⟩

lemma mul_left (hf : TestOn U f) (cg : Continuous g) : TestOn U (fun x => g x * f x) :=
  hf.of_subset (cg.mul hf.continuous) tsupport_mul_subset_right

lemma mul_right (hf : TestOn U f) (cg : Continuous g) : TestOn U (fun x => f x * g x) :=
  hf.of_subset (hf.continuous.mul cg) tsupport_mul_subset_left

lemma comp (hf : TestOn U f) {p : Y → X} (hp : IsProperMap p) :
    TestOn (p ⁻¹' U) (fun y => f (p y)) := by
  have h := tsupport_comp_subset_preimage f hp.continuous
  exact ⟨hf.continuous.comp hp.continuous,
    (hp.isCompact_preimage hf.compact).of_isClosed_subset (isClosed_tsupport _) h,
    h.trans (preimage_mono hf.support)⟩

end TestOn

namespace NTest

lemma mono (hf : NTest U f) (h : U ⊆ V) : NTest V f :=
  ⟨hf.toTestOn.mono h,hf.nonneg⟩

lemma zero : NTest U (fun _ => 0) := ⟨TestOn.zero, fun _ => le_refl _⟩

lemma add (hf : NTest U f) (hg : NTest U g) : NTest U (fun x => f x + g x) :=
  ⟨hf.toTestOn.add hg.toTestOn, fun x => add_nonneg (hf.nonneg x) (hg.nonneg x)⟩

lemma mul_left (hf : NTest U f) (cg : Continuous g) (hg : ∀ x, 0 ≤ g x) :
    NTest U (fun x => g x * f x) :=
  ⟨hf.toTestOn.mul_left cg, fun x => mul_nonneg (hg x) (hf.nonneg x)⟩

lemma comp (hf : NTest U f) {p : Y → X} (hp : IsProperMap p) :
    NTest (p ⁻¹' U) (fun y => f (p y)) :=
  ⟨hf.toTestOn.comp hp, fun y => hf.nonneg (p y)⟩

lemma cutoff [T2Space X] [LocallyCompactSpace X] (hU : IsOpen U)
    {K : Set X} (hK : IsCompact K) (h : K ⊆ U) :
    ∃ f, NTest U f ∧ (∀ x, f x ≤ 1) ∧ (∀ x ∈ K, f x = 1) := by
  obtain ⟨f,one,c,s,b⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hU h
  exact ⟨f, ⟨⟨f.continuous,c,s⟩, fun x => (b x).1⟩, fun x => (b x).2, fun _ hx => one hx⟩

end NTest

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
