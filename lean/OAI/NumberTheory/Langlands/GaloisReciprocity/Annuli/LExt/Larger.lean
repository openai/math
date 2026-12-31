module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt.LocalBasic

/-!
# Enlarging the final local extension

Use large jumps precisely at integer costs to force the strict contribution
to the capped sum to be small on *all* refinements. Also keep last cost bounded
while making maximum height tiny.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt

variable {p : ℕ} [Fact p.Prime] (K : LExt p)

abbrev field := K.toIntermediateField

lemma eventually_mem (x : QpBar p) : ∀ᶠ K : LExt p in atTop, x ∈ K.field := by
  let K : LExt p := FiniteGaloisIntermediateField.adjoin ℚ_[p] {x}
  have hx : x ∈ K.field := FiniteGaloisIntermediateField.subset_adjoin _ _ rfl
  exact (eventually_ge_atTop K).mono fun L h ↦ (show K.field ≤ L.field from h) hx

lemma eventually_subset (S : Finset (QpBar p)) :
    ∀ᶠ K : LExt p in atTop, (S : Set (QpBar p)) ⊆ K.field :=
  (eventually_all_finite S.finite_toSet).mpr fun x _ ↦ eventually_mem x

lemma coe_proj (g : Gp p) (x : K) : (K.proj g x : QpBar p) = g x :=
  g.restrictNormal_commutes K x

lemma proj_eq_iff (g h : Gp p) :
    K.proj g = K.proj h ↔ Set.EqOn g h K.field := by
  constructor
  · intro e x hx
    let y : K := ⟨x, hx⟩
    change g y = h y
    rw [← K.coe_proj, ← K.coe_proj, e]
  · intro e
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    rw [K.coe_proj, K.coe_proj]
    exact e x.prop

lemma restrict_eq {K L : LExt p} (h : K ≤ L) {a b} (e : L.proj a = L.proj b) :
    K.proj a = K.proj b :=
  (K.proj_eq_iff _ _).mpr (((L.proj_eq_iff _ _).mp e).mono h)

lemma proj_one_iff (g : Gp p) :
    K.proj g = 1 ↔ ∀ x ∈ K.field, g x = x := by
  rw [← map_one K.proj, K.proj_eq_iff]
  rfl

lemma eventually_tail_bot : ∀ᶠ c in atTop, K.tail c = ⊥ := by
  have : ∀ᶠ c in atTop, ∀ i : K.G, i ∈ K.tail c → i = 1 := by
    rw [eventually_all]
    intro i
    by_cases h : i = 1
    · exact .of_forall fun _ _ ↦ h
    filter_upwards [eventually_ge_atTop (Ram.upperEnd ℚ_[p] K i + 1)] with c hc hi
    exact False.elim (not_lt.mpr (le_sub_iff_add_le.mpr hc)
      ((Ram.mem_upperPlus_iff_end ℚ_[p] K h _).mp hi).2)
  exact this.mono fun c hc ↦ le_bot_iff.mp fun i hi ↦ hc i hi

variable [Theory p]

lemma proj_mem {c} {g : Gp p} (hg : g ∈ cut p c) : K.proj g ∈ K.tail c := by
  rw [← K.proj_cut]
  exact ⟨g, hg, rfl⟩

lemma lift {c} {i : K.G} (hi : i ∈ K.tail c) : ∃ g ∈ cut p c, K.proj g = i := by
  rw [← K.proj_cut] at hi
  exact hi

lemma tail_bot_iff (c) : K.tail c = ⊥ ↔
    K.field ≤ IntermediateField.fixedField (cut p c) := by
  constructor
  · intro e x hx
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    have hm := K.proj_mem hg
    rw [e] at hm
    exact (K.proj_one_iff _).mp hm _ hx
  · intro h
    refine le_bot_iff.mp ?_
    intro i hi
    obtain ⟨g, hg, rfl⟩ := K.lift hi
    exact (K.proj_one_iff _).mpr fun x hx ↦ (IntermediateField.mem_fixedField_iff _ _).mp (h hx) g hg

lemma sup_tail {K L : LExt p} {c} (hK : K.tail c = ⊥) (hL : L.tail c = ⊥) :
    tail (K ⊔ L) c = ⊥ :=
  (tail_bot_iff _ _).mpr (sup_le ((K.tail_bot_iff _).mp hK) ((L.tail_bot_iff _).mp hL))

lemma eventually_fixed (x : QpBar p) :
    ∀ᶠ c in atTop, ∀ g ∈ cut p c, g x = x := by
  obtain ⟨K, hK⟩ := (eventually_mem x).exists
  filter_upwards [K.eventually_tail_bot] with c hc
  exact (IntermediateField.mem_fixedField_iff _ _).mp ((K.tail_bot_iff c).mp hc hK)

/-- If L witnesses jump from left to bottom, any larger K still has jump at least as
large (though not necessarily ending at bottom). -/
lemma left_card_ge {L : LExt p} (h : L ≤ K) {c} (hL : L.tail c = ⊥) :
    Nat.card (L.left c) * Nat.card (K.tail c) ≤ Nat.card (K.left c) := by
  have : ∀ i : L.left c, ∃ g ∈ AbsGal.upper ℚ_[p] (c - 1), L.proj g = i.val := by
    intro i
    exact (L.proj_left c).ge i.prop
  choose g hg he using this
  choose r hr re using fun i : K.tail c ↦ K.lift i.prop

  have hrL (j) : L.proj (r j) = 1 := hL.le (L.proj_mem (hr j))
  let f : L.left c × K.tail c → K.left c := fun (i, j) ↦
    ⟨K.proj (g i * r j), (K.proj_left c).le
      ⟨_, (AbsGal.upper _ _).mul_mem (hg i) (AbsGal.upperPlus_le_upper _ _ (hr j)), rfl⟩⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective f
  rintro ⟨i, j⟩ ⟨i', j'⟩ hff
  have ee : K.proj (g i * r j) = K.proj (g i' * r j') :=
    congrArg (fun x : K.left c ↦ x.val) hff
  have ll := restrict_eq h ee
  rw [map_mul, map_mul, he, he, hrL, hrL, mul_one, mul_one] at ll
  obtain rfl : i = i' := Subtype.ext ll
  rw [map_mul, map_mul, re, re] at ee
  obtain rfl : j = j' := Subtype.ext (mul_left_cancel ee)
  rfl

lemma jump_tax (p : ℕ) [Fact p.Prime] [Theory p] (c : ℕ) (hc : 1 < c)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : LExt p, L.tail c = ⊥ ∧ ∀ K ≥ L, K.tax c ≤ δ := by
  have hcp : 0 < (c : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hc
  obtain ⟨N, hN⟩ := exists_nat_gt (c / δ)
  have hNp : 0 < (N : ℝ) := (div_pos hcp hδ).trans hN
  obtain ⟨L, hL, hl⟩ := jump (p := p) c hc N
  refine ⟨L, hL, fun K h ↦ (mul_le_mul_iff_right₀ hNp).mp ?_⟩
  calc
    _ = (N : ℝ) * Nat.card (K.tail c) * K.ht c := by rw [tax, mul_assoc]
    _ ≤ Nat.card (K.left c) * K.ht c := by
      apply mul_le_mul_of_nonneg_right _ (K.ht_nonneg hcp.le)
      exact_mod_cast (Nat.mul_le_mul_right _ hl).trans (K.left_card_ge h hL)
    _ ≤ c := K.left_tax_le hcp
    _ ≤ _ := ((div_lt_iff₀ hδ).mp hN).le

lemma eventually_tax (p : ℕ) [Fact p.Prime] [Theory p] (c : ℕ) (hc : 1 < c)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ K : LExt p in atTop, K.tax c ≤ δ := by
  obtain ⟨L, _, h⟩ := jump_tax p c hc hδ
  exact eventually_atTop.mpr ⟨L, h⟩

lemma eventually_small (c : ℕ) (hc : 1 < c) :
    ∀ᶠ H : ℕ in atTop, ∀ δ : ℝ, 0 < δ → ∃ L ≥ K, L.Small H c δ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually K.eventually_tail_bot,
    eventually_ge_atTop c] with H hK hH
  intro δ hδ
  obtain ⟨E, hE, e⟩ := jump_tax p c hc hδ
  obtain ⟨F, hF, f⟩ := jump_tax p H (hc.trans_le hH) hδ
  let L := K ⊔ (E ⊔ F)
  refine ⟨L, le_sup_left, ⟨sup_tail hK (sup_tail ?_ hF), ?_, ?_⟩⟩
  · exact le_bot_iff.mp ((E.tail_anti (by exact_mod_cast hH)).trans hE.le)
  · exact (L.ht_le_tax (by positivity)).trans (f L (le_sup_right.trans le_sup_right))
  · exact e L (le_sup_left.trans le_sup_right)

lemma bundle_bound (S : Finset (QpBar p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : LExt p in atTop,
      ∀ {I : Type} (s : Finset I) (g : I → Gp p),
        Set.InjOn (K.proj ∘ g) s →
        ∀ w : Gp p, (∀ i ∈ s, ¬ ∀ a ∈ S, w a = g i a) →
          ∑ i ∈ s, K.touch (K.proj w) (K.proj (g i)) ≤ C := by
  have : ∀ᶠ c in atTop, ∀ x ∈ S, ∀ σ ∈ cut p c, σ x = x :=
    (eventually_all_finite S.finite_toSet).mpr fun x _ ↦ eventually_fixed x
  obtain ⟨C, hc, hC⟩ := ((eventually_gt_atTop 0).and this).exists
  refine ⟨C, hc, ?_⟩
  filter_upwards [eventually_subset S] with K hK
  intro I s g hg w hw
  let f : I → K.G := fun i ↦ (K.proj w)⁻¹ * K.proj (g i)
  have hf : Set.InjOn f s :=
    fun _ xi _ yi e ↦ hg xi yi (mul_left_cancel e)
  have out (i) (hi : i ∈ s) : f i ∉ K.tail C := by
    intro h
    obtain ⟨σ, hσ, e⟩ := K.lift h
    have e' : K.proj (w * σ) = K.proj (g i) := by
      rw [map_mul, e]
      exact mul_inv_cancel_left _ _
    exact hw i hi fun x hx ↦ by
      have k := (K.proj_eq_iff _ _).mp e' (hK hx)
      rwa [AlgEquiv.mul_apply, hC _ hx _ hσ] at k

  classical
  let := Fintype.ofFinite K.G
  calc
    _ = ∑ i ∈ s, K.cap C (f i) :=
      Finset.sum_congr rfl fun i hi ↦ (K.cap_outside hc.le (out i hi)).symm
    _ = ∑ j ∈ s.image f, K.cap C j := (Finset.sum_image hf).symm
    _ ≤ ∑ j, K.cap C j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ ↦ K.cap_nonneg hc.le j)
    _ = C := by rw [← finsum_eq_sum_of_fintype, K.sum_cap hc.le]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt
