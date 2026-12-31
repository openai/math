module

public import OAI.NumberTheory.Langlands.CMMask
public import OAI.NumberTheory.Langlands.Consequences
public import OAI.ArithmeticGeometry.Langlands.SplitGenericBasic

import OAI.NumberTheory.Langlands.CoefficientComparison

/-!
# Recovering the least label: masking and common detection

The argument for a family (later, positive dimensional geometric representations)
with two additive measurements: least Hodge label and least slope.

A nonnegative-label object *detects* an embedding if any slope test there gives
zero, generically. By tensoring together finitely many detecting objects,
some label is universally zero for such objects. To produce detecting objects,
focus on one CM class and mask the object of interest by adding balanced labels
so high off that class that a zero slope has to come from the class.

In the Galois case, for objects where the slopes already depend only on CM
classes, the masked object ends up detecting that whole class, and must have
zero labels throughout the class by applying the common detection principle
to its conjugates. This recovers the labels of the original object.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Labels

open ArithmeticGeometry.Langlands

open _root_.NumberField _root_.Filter

variable (p : ℕ) [Fact p.Prime]

structure Test where
  q : Nat.Primes
  P : QpBar p →+* QpBar q.val

variable {p}
variable (F : Type) [Field F] [NumberField F] (p) (α : Type*)

local notation "Emb" => F →+* QpBar p


structure Family where
  ht : α → (Emb) → ℤ
  slope : α → FinPlace F → Test p → ℝ
  add (X Y : α) : ∃ Z,
    (∀ τ, ht Z τ = ht X τ + ht Y τ) ∧
    ∀ᶠ v in splitGenericPlaces F, ∀ t, v.p = t.q → slope Z v t = slope X v t + slope Y v t
  conj (X : α) (g : F ≃+* F) : ∃ Y,
    (∀ τ, ht Y τ = ht X (τ.comp g.toRingHom)) ∧
    ∀ᶠ v in splitGenericPlaces F, ∀ t, v.p = t.q →
      slope Y v t = slope X (v.restrict g.toRingHom) t
  line {f : (Emb) → ℤ} {w} : LabelBalanced f w → ∃ Y, ht Y = f ∧
    ∀ᶠ v in splitGenericPlaces F, ∀ t, v.p = t.q →
      ∀ τ ∈ v.labelFiber t.P, slope Y v t = f τ
  nonneg (X : α) : (∀ τ, 0 ≤ ht X τ) →
    ∀ᶠ v in splitGenericPlaces F, ∀ t, v.p = t.q → 0 ≤ slope X v t
  attain (X : α) : (∀ τ, 0 ≤ ht X τ) → (∃ τ, ht X τ = 0) →
    ∀ᶠ v in splitGenericPlaces F, ∃ t, v.p = t.q ∧ slope X v t = 0

variable {p F α} (H : Family p F α)

def Family.Detects (X : α) (τ : Emb) : Prop :=
  (∀ σ, 0 ≤ H.ht X σ) ∧
  ∀ᶠ v in splitGenericPlaces F, ∀ t, v.p = t.q → τ ∈ v.labelFiber t.P → H.slope X v t = 0


lemma Test.nonempty {v : FinPlace F} {t : Test p} (e : v.p = t.q) :
    (v.labelFiber t.P).Nonempty :=
  v.labelFiber_nonempty _ (congrArg Subtype.val e)

namespace Family

lemma shift (X : α) {f : (Emb) → ℤ} {w} (hf : LabelBalanced f w) :
    ∃ Y, (∀ τ, H.ht Y τ = H.ht X τ + f τ) ∧
      ∀ᶠ v in splitGenericPlaces F, ∀ t, v.p = t.q →
        ∀ τ ∈ v.labelFiber t.P, H.slope Y v t = H.slope X v t + f τ := by
  obtain ⟨A, rfl, ha⟩ := H.line hf
  obtain ⟨Y, hy, e⟩ := H.add X A
  refine ⟨Y, hy, ?_⟩
  filter_upwards [ha, e] with v ha' e' t ht τ hτ
  rw [e' t ht, ha' t ht τ hτ]

lemma lower (X : α) (m : ℤ) (hm : ∀ τ, m ≤ H.ht X τ) :
    ∀ᶠ v in splitGenericPlaces F, ∀ t, v.p = t.q → m ≤ H.slope X v t := by
  obtain ⟨Y, hy, e⟩ := H.shift X (f := fun _ ↦ -m) (fun _ _ _ _ ↦ rfl)
  filter_upwards [e, H.nonneg Y (fun τ ↦ by rw [hy, ← sub_eq_add_neg]; exact sub_nonneg.mpr (hm τ))]
    with v he h t ht
  obtain ⟨τ, hτ⟩ := Test.nonempty ht
  simpa [he t ht τ hτ, ← sub_eq_add_neg, sub_nonneg] using h t ht

variable [(splitGenericPlaces F).NeBot]


lemma common_detection (τ : Emb) :
    ∃ σ, ∀ X, H.Detects X τ → H.ht X σ = 0 := by
  classical
  by_contra! h
  have all (s : Finset (Emb)) : ∃ X, H.Detects X τ ∧ ∀ σ ∈ s, 0 < H.ht X σ := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨X, hX, -⟩ := h τ
      exact ⟨X, hX, by simp⟩
    | @insert σ s _ ih =>
      obtain ⟨X, hx, hx'⟩ := ih
      obtain ⟨Y, hy, hy'⟩ := h σ
      obtain ⟨Z, hz, e⟩ := H.add X Y
      refine ⟨Z, ⟨fun ρ ↦ by rw [hz]; exact add_nonneg (hx.1 _) (hy.1 _), ?_⟩, ?_⟩
      · filter_upwards [e, hx.2, hy.2] with v he h1 h2 t ht hm
        rw [he t ht, h1 t ht hm, h2 t ht hm, zero_add]
      · intro ρ hρ
        rw [hz]
        rcases Finset.mem_insert.mp hρ with rfl | hρ
        · exact add_pos_of_nonneg_of_pos (hx.1 _) ((hy.1 _).lt_of_ne hy'.symm)
        · exact add_pos_of_pos_of_nonneg (hx' _ hρ) (hy.1 _)
  obtain ⟨X, hx, hp⟩ := all Finset.univ
  obtain ⟨v, h0, h1⟩ := (hx.2.and (H.lower X 1
    (fun σ ↦ Int.add_one_le_iff.mpr (hp σ (Finset.mem_univ _))))).exists
  obtain ⟨P, hP⟩ := v.exists_comparison τ
  apply (zero_lt_one' ℝ).not_ge
  simpa [h0 ⟨_, P⟩ rfl hP] using h1 ⟨_, P⟩ rfl

variable [IsGalois ℚ F]

lemma detecting_class (Y : α) (τ : Emb)
    (h : ∀ σ, SameCM τ σ → H.Detects Y σ)
    (hoff : ∀ σ, ¬SameCM τ σ → 0 < H.ht Y σ) :
    H.ht Y τ = 0 := by
  obtain ⟨σ, hσ⟩ := H.common_detection τ
  have hs : SameCM τ σ := by
    by_contra hn
    exact (hoff σ hn).ne' (hσ Y (h τ (SameCM.refl τ)))
  obtain ⟨g, hg⟩ := exists_automorphism_comp σ τ
  obtain ⟨Z, hz, e⟩ := H.conj Y g
  have hcm : SameCM τ (τ.comp g.toRingHom) := by
    simpa only [hg] using hs.symm.comp g.toRingHom
  have hy := h _ hcm
  have hd : H.Detects Z τ := by
    refine ⟨fun ρ ↦ by rw [hz]; exact hy.1 _, ?_⟩
    filter_upwards [e, (tendsto_splitGenericPlaces_restrict g.toRingHom).eventually hy.2]
      with v he hdet t ht hm
    rw [he t ht]
    exact hdet t ((v.p_restrict _).trans ht) (FinPlace.comp_mem_labelFiber _ hm)
  simpa only [hz, hg] using hσ Z hd


lemma recover {E : Type} [Field E] [NumberField E] [IsCMField E] (j : E →+* F)
    (X : α)
    (cm : ∀ᶠ v in splitGenericPlaces F, ∀ t u, v.p = t.q → v.p = u.q →
      ∀ τ ∈ v.labelFiber t.P, ∀ σ ∈ v.labelFiber u.P,
        SameCM τ σ → H.slope X v t = H.slope X v u)
    (τ : Emb) :
    ∀ᶠ v in splitGenericPlaces F, ∀ t, v.p = t.q → τ ∈ v.labelFiber t.P →
      H.slope X v t = H.ht X τ := by
  classical
  let D := Finset.univ.filter (SameCM τ)
  have hD (σ) : σ ∈ D ↔ SameCM τ σ := by simp [D]
  obtain ⟨σ, hσ, hmin⟩ := D.exists_min_image (H.ht X) ⟨τ, (hD _).mpr (SameCM.refl τ)⟩
  obtain ⟨m, hm⟩ := (Set.finite_range (H.ht X)).bddBelow
  have hlow (ρ) : m ≤ H.ht X ρ := hm (Set.mem_range_self _)
  obtain ⟨i⟩ := exists_padic_complex_equiv p
  obtain ⟨f, ⟨w, hf⟩, hon, hoff⟩ :=
    exists_labelBalanced_mask i.toRingHom (SameCM τ) (fun _ ↦ -H.ht X σ)
      (fun _ _ h ↦ ⟨fun e ↦ e.trans h, fun e ↦ e.trans h.symm⟩) (fun _ _ _ ↦ rfl)
      (fun ρ h1 h2 ↦ not_sameCM_embConj _ j ρ (h1.symm.trans h2)) (-m)
  obtain ⟨Y, hy, e⟩ := H.shift X hf
  have hp (ρ) (ho : ¬SameCM τ ρ) : 0 < H.ht Y ρ := by
    rw [hy]; linarith only [hoff ρ ho, hlow ρ]
  have hn (ρ) : 0 ≤ H.ht Y ρ := by
    by_cases ho : SameCM τ ρ
    · rw [hy, hon _ ho, ← sub_eq_add_neg]; exact sub_nonneg.mpr (hmin _ ((hD _).mpr ho))
    · exact (hp ρ ho).le
  have hz : H.ht Y σ = 0 := by rw [hy, hon σ ((hD _).mp hσ), add_neg_cancel]
  have hd (ρ) (hc : SameCM τ ρ) : H.Detects Y ρ := by
    refine ⟨hn, ?_⟩
    filter_upwards [cm, e, H.lower X m hlow, H.attain Y hn ⟨σ, hz⟩]
      with v hcm he hb ha t ht hr
    obtain ⟨u, hu, heq⟩ := ha
    obtain ⟨μ, hm⟩ := Test.nonempty hu
    have ho : SameCM τ μ := by
      by_contra no
      have hf' : -(m : ℝ) < f μ := by exact_mod_cast hoff _ no
      linarith only [heq, he u hu μ hm, hf', hb u hu]
    rw [← heq, he t ht ρ hr, he u hu μ hm, hon ρ hc, hon μ ho,
      hcm t u ht hu ρ hr μ hm (hc.symm.trans ho)]
  have he : (0 : ℝ) = (H.ht X τ : ℝ) + f τ := by
    exact_mod_cast ((H.detecting_class Y τ hd hp).symm.trans (hy τ))
  filter_upwards [e, (hd τ (SameCM.refl τ)).2] with v he' h0 t ht hm
  exact add_right_cancel (((he' t ht τ hm).symm.trans (h0 t ht hm)).trans he)

end Family
end OAI.NumberTheory.Langlands.WeightMonodromy.Labels
