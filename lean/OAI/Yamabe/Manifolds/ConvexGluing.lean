module

public import OAI.Yamabe.Manifolds.PartitionOfUnity

namespace OAI
/-!
Convex gluing by local binary combinations.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds

open Set Filter Topology

variable {X E : Type*} [TopologicalSpace X] [Space X] [AddCommGroup E] [Module ℝ E]

/-- A local predicate closed under smooth binary convex combinations
is closed under finite smooth convex combinations. -/
lemma convexGerm_sum {s : Set X} {x : X} (n : ℕ∞) (hx : x ∈ s) (p : (X → E) → Prop)
    (hc : ∀ f g, p f → g =ᶠ[𝓝[s] x] f → p g)
    (hm : ∀ f g, p f → p g → ∀ t : X → ℝ, SmoothWithin n t s x →
      (∀ᶠ y in 𝓝[s] x, t y ∈ Icc 0 1) → p (fun y ↦ (1 - t y) • f y + t y • g y))
    {ι : Type*} {w : ι → X → ℝ} {f : ι → X → E} {a : Finset ι}
    (hw : ∀ i ∈ a, SmoothWithin n (w i) s x)
    (hf : ∀ i ∈ a, p (f i))
    (hs : ∀ᶠ y in 𝓝[s] x, (∀ i ∈ a, 0 ≤ w i y) ∧ ∑ i ∈ a, w i y = 1) :
    p (fun y ↦ ∑ i ∈ a, w i y • f i y) := by
  classical
  obtain ⟨k, hk, hkx⟩ : ∃ k ∈ a, 0 < w k x := by
    by_contra! h
    have h' := Finset.sum_nonpos h
    rw [(hs.self_of_nhdsWithin hx).2] at h'
    exact zero_lt_one.not_ge h'
  let W (b : Finset ι) (y : X) := ∑ i ∈ b, w i y
  let V (b : Finset ι) (y : X) := ∑ i ∈ b, w i y • f i y
  suffices h : ∀ b ⊆ a, k ∈ b → p (fun y ↦ (W b y)⁻¹ • V b y) by
    refine hc _ _ (h a le_rfl hk) (hs.mono fun y hy ↦ ?_)
    simp only [W, V, hy.2, inv_one, one_smul]
  have pos (b : Finset ι) (hb : b ⊆ a) (hk : k ∈ b) :
      ∀ᶠ y in 𝓝[s] x, 0 < W b y := by
    filter_upwards [hs, (hw k (hb hk)).continuousWithinAt.eventually (lt_mem_nhds hkx)]
      with y hy hk' using Finset.sum_pos' (fun i hi ↦ hy.1 i (hb hi)) ⟨k, hk, hk'⟩
  intro b
  induction b using Finset.strongInductionOn with
  | _ b ih =>
    intro hb hk
    have hp := pos b hb hk
    by_cases h : b ⊆ {k}
    · have hb' : b = {k} := h.antisymm (Finset.singleton_subset_iff.mpr hk)
      subst b
      refine hc _ _ (hf k (hb hk)) ?_
      simp only [W, V, Finset.sum_singleton] at hp ⊢
      filter_upwards [hp] with y hy using inv_smul_smul₀ hy.ne' _
    obtain ⟨i, hi, hik⟩ := Finset.not_subset.mp h
    simp only [Finset.mem_singleton] at hik
    let c := b.erase i
    have hcb : c ⊂ b := Finset.erase_ssubset hi
    have hca : c ⊆ a := hcb.1.trans hb
    have hkc : k ∈ c := Finset.mem_erase.mpr ⟨Ne.symm hik, hk⟩
    have hW : SmoothWithin n (W b) s x := SmoothWithin.sum fun j hj ↦ hw j (hb hj)
    refine hc _ _ (hm _ _ (ih c hcb hca hkc) (hf i (hb hi)) _
      ((hw i (hb hi)).div hW (hp.self_of_nhdsWithin hx).ne') ?_) ?_
    · filter_upwards [hp, hs] with y hby hy
      exact ⟨div_nonneg (hy.1 _ (hb hi)) hby.le, (div_le_one hby).mpr
        (Finset.single_le_sum (f := fun j ↦ w j y) (fun j hj ↦ hy.1 j (hb hj)) hi)⟩
    · filter_upwards [hp, pos c hca hkc] with y hby hcy
      have he : W c y + w i y = W b y := Finset.sum_erase_add _ _ hi
      have hcoef : 1 - w i y / W b y = (W b y)⁻¹ * W c y := by
        field_simp
        linarith
      have hv : V c y + w i y • f i y = V b y := Finset.sum_erase_add _ _ hi
      rw [← hv, hcoef, div_eq_inv_mul, smul_add, mul_smul, mul_smul,
        smul_inv_smul₀ hcy.ne']

/-- A local predicate closed under smooth pointwise convex combinations
passes from local to global by a smooth partition of unity.
The functions are raw and the predicate encodes both regularity and constraints.
No topology needed on the target. -/
lemma convexGlue (n : ℕ∞) [HasSmoothBumps n X] {s : Set X} [LindelofSpace s]
    (p : X → (X → E) → Prop)
    (hc : ∀ x ∈ s, ∀ f g, p x f → g =ᶠ[𝓝[s] x] f → p x g)
    (hm : ∀ x ∈ s, ∀ f g, p x f → p x g → ∀ t : X → ℝ, SmoothWithin n t s x →
      (∀ᶠ y in 𝓝[s] x, t y ∈ Icc 0 1) → p x (fun y ↦ (1 - t y) • f y + t y • g y))
    (hl : ∀ x ∈ s, ∃ f, ∀ᶠ y in 𝓝[s] x, p y f) :
    ∃ f, ∀ x ∈ s, p x f := by
  classical
  choose f hf using fun x : s ↦ hl x x.property
  obtain ⟨ρ, hρ, hU⟩ := partitionOfUnity n (fun i ↦ {y : s | p y (f i)}) fun x ↦ by
    have h := hf x
    rw [← map_nhds_subtype_val] at h
    exact ⟨x, eventually_map.mp h⟩
  let w (i : s) (x : X) := if hx : x ∈ s then ρ i ⟨x, hx⟩ else 0
  have we (i) (y : s) : w i y = ρ i y := dite_eq_left y.property
  have hw (i) : SmoothOn n (w i) s := by
    apply smooth_restrict_iff.mp
    rw [show s.domRestrict (w i) = ρ i from funext (we i)]
    exact hρ i
  refine ⟨fun x ↦ ∑ᶠ i, w i x • f i x, fun x hx ↦ ?_⟩
  let a := ρ.fintsupport ⟨x, hx⟩
  have hfa : ∀ i ∈ a, p x (f i) :=
    fun i hi ↦ hU i ((ρ.mem_fintsupport_iff _ _).mp hi)
  refine hc x hx _ _ (convexGerm_sum n hx _ (hc x hx) (hm x hx)
    (fun i _ ↦ hw i x hx) hfa ?_) ?_
  · rw [nhdsWithin_eq_map_subtype_coe hx, eventually_map]
    filter_upwards [ρ.eventually_finsupport_subset _] with y hy
    simp only [we]
    exact ⟨fun _ _ ↦ ρ.nonneg _ _, ρ.sum_finsupport' (mem_univ y) hy⟩
  · rw [nhdsWithin_eq_map_subtype_coe hx, EventuallyEq, eventually_map]
    filter_upwards [ρ.eventually_finsupport_subset _] with y hy
    simp only [we]
    refine finsum_eq_sum_of_support_subset _ (fun i hi ↦ hy ((ρ.mem_finsupport y).mpr ?_))
    exact fun he ↦ hi (by beta_reduce at he ⊢; rw [he, zero_smul])

lemma convexGlue_univ (n : ℕ∞) [HasSmoothBumps n X] [LindelofSpace X]
    (p : X → (X → E) → Prop)
    (hc : ∀ x f g, p x f → g =ᶠ[𝓝 x] f → p x g)
    (hm : ∀ x f g, p x f → p x g → ∀ t : X → ℝ, SmoothAt n t x →
      (∀ᶠ y in 𝓝 x, t y ∈ Icc 0 1) → p x (fun y ↦ (1 - t y) • f y + t y • g y))
    (hl : ∀ x, ∃ f, ∀ᶠ y in 𝓝 x, p y f) :
    ∃ f, ∀ x, p x f := by
  have : LindelofSpace (univ : Set X) := isLindelof_iff_lindelofSpace.mp isLindelof_univ
  have h := convexGlue n (s := (univ : Set X)) p
  simp only [mem_univ, true_implies, nhdsWithin_univ] at h
  exact h hc hm hl

end Yamabe.Manifolds

end

end

end OAI
