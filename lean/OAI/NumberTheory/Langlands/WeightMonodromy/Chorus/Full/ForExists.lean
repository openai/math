module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.For
public import OAI.ArithmeticGeometry.Langlands.PEmbedding
public import OAI.NumberTheory.Langlands.LField.Basic
import OAI.NumberTheory.Langlands.GeoDescent
import OAI.NumberTheory.Langlands.FRep.RowsDensity
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Exists

/-!
# Existence of rows, with prescribed scale

Apply over the completion of an enlarged field E. The desired norm
of the scaling factor is given by ‖z‖.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chorus

open ArithmeticGeometry.Langlands

open Module Submodule Set

variable {G I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Fintype I] [Nonempty I]

public theorem Full.exists_for {K L : Type} [NormedField K] [Field L] [CharZero L]
    {c : Chorus L G I} (hc : c.Full) (j : K →+* L) (ha : ∀ i, c.a i ∈ range j)
    (hd : ∀ i, ∃ Y : FRep K G, Y.IsContinuous ∧ (Y.map j).Iso (c.V i)) :
    ∃ z : K, z ≠ 0 ∧ ∀ γ : K, ‖γ‖ = ‖z‖ → ∃ R : Rows G K, R.For c j (j γ) := by
  choose Y hy hy' using hd
  have hs : span K (range fun g i => (Y i).ρ g) = ⊤ :=
    FRep.span_range_of_map Y j
      (FRep.span_range_of_iso (fun i => (hy' i).symm) hc.density)
  choose a ha using ha
  have ha0 i : a i ≠ 0 := fun e => hc.ne i (by rw [← ha, e, map_zero])
  let f g := ∑ i, a i * (Y i).char g
  have hf : Continuous f :=
    continuous_finsetSum _ fun i _ => (hy i).continuous_char.const_mul _
  have hj g : j (f g) = c.char g := by
    simp only [char, f, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul, ha, ← (hy' i).char, (Y i).char_map]
  obtain ⟨g, _, hg⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.norm.continuousOn
  have hg g' : ‖f g'‖ ≤ ‖f g‖ := hg (mem_univ _)
  have hp : 0 < ‖f g‖ := by
    by_contra! hn
    apply hc.char_ne_zero
    funext g'
    rw [← hj, norm_le_zero_iff.mp ((hg g').trans hn), map_zero, Pi.zero_apply]
  refine ⟨(f g)⁻¹, inv_ne_zero (norm_pos_iff.mp hp), fun γ hγ => ?_⟩
  rw [norm_inv] at hγ
  have hn : γ ≠ 0 := norm_pos_iff.mp (hγ.symm ▸ inv_pos.mpr hp)
  have he g' : ∑ i, γ * a i * (Y i).char g' = γ * f g' := by
    simp only [mul_assoc, f, Finset.mul_sum]
  refine (Rows.exists_realization Y hy hs
    (fun i => mul_ne_zero hn (ha0 i)) ?low ?hi).imp ?_
  case low =>
    intro g'
    rw [he, norm_mul, hγ, inv_mul_le_iff₀ hp, mul_one]
    exact hg _
  case hi =>
    exact ⟨g, by rw [he, norm_mul, hγ, inv_mul_cancel₀ hp.ne']⟩
  rintro R ⟨hr, hc⟩
  refine ⟨fun g' => ?_, Y, hy', hr⟩
  rw [hc, he, map_mul, hj]

open Filter

public theorem Full.eventually_for {p : ℕ} [Fact p.Prime] {c : Chorus (QpBar p) G I}
    (hc : c.Full) (h : ∀ i, (c.V i).IsContinuous) (σ : AlgClosure ℚ →+* QpBar p) :
    ∀ᶠ E : LField in atTop, ∀ (v : FinPlace E) (τ : PEmbedding p v.Comp),
      pEmbeddingRes ⟨v, τ⟩ = σ.comp E.emb →
      ∃ z : v.Comp, z ≠ 0 ∧ ∀ γ : v.Comp, ‖γ‖ = ‖z‖ →
        ∃ R : Rows G v.Comp, R.For c τ.val (τ.val γ) := by
  filter_upwards [eventually_all.mpr (fun i => QpBar.eventually_mem_range σ (c.a i)),
    eventually_all.mpr (fun i => (h i).eventually_descent σ)] with E ha hd v τ hτ
  exact hc.exists_for τ.val (fun i => ha i v τ hτ) (fun i => hd i v τ hτ)

end OAI.NumberTheory.Langlands.WeightMonodromy.Chorus
