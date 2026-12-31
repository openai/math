module

public import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.Score.Bounds

/-! Finite-step specialization without completeness. -/

public section

namespace OAI.NumberTheory.Langlands.Prism

open Set

variable {X Y : Type*} [Lattice X] [Ranked X] [BT X] {o : X}
  [Lattice Y] [Ranked Y] [BT Y] {p : Y}
  {L : Type*} [CompleteLattice L] {F : Score L}

private theorem grid [Ranked L] [CutOK L] (h : F.FiniteStep) :
    ∃ (a : ℝ) (s : Finset ℝ), F.ge a = ⊤ ∧ s.Nonempty ∧ (∀ t ∈ s, a ≤ t) ∧
      ∀ b, F.ge b ≠ ⊥ → ∃ t ∈ s, b ≤ t ∧ F.ge b ≤ F.ge t := by
  obtain ⟨a,r,ha,hr⟩ := h.bounded
  rw [← Score.ge_eq_top] at ha
  rw [← Score.gt_eq_bot] at hr
  let f u := max a (sSup {t | u ≤ F.ge t})
  have hf := Set.Finite.image f h
  refine ⟨a, hf.toFinset, ha, ?_, ?_, fun b hb =>
    ⟨f (F.ge b), hf.mem_toFinset.mpr (mem_image_of_mem f (mem_range_self _)), ?_⟩⟩
  · exact ⟨_, hf.mem_toFinset.mpr (mem_image_of_mem f (mem_range_self a))⟩
  · intro t ht
    obtain ⟨_, _, rfl⟩ := hf.mem_toFinset.mp ht
    exact le_max_left ..
  · have hu : BddAbove {t | F.ge b ≤ F.ge t} := ⟨r, fun t ht => le_of_not_gt fun k =>
      hb (bot_unique (le_trans ht ((F.ge_le_gt k).trans hr.le)))⟩
    rw [show f (F.ge b) = sSup {t | F.ge b ≤ F.ge t} from
      max_eq_right (le_csSup hu (by simp [ha]))]
    refine ⟨le_csSup hu le_rfl, ?_⟩
    rw [F.ge_eq (sSup _)]
    refine le_iInf₂ fun t ht => ?_
    obtain ⟨v,hv,k⟩ := exists_lt_of_lt_csSup (show {t | F.ge b ≤ F.ge t}.Nonempty from
      ⟨b, le_rfl⟩) ht
    exact le_trans hv (F.ge_antitone k.le)

variable [Ranked L] [CutOK L] (R : Prism L o)

private theorem sends_grid {a : ℝ} {s : Finset ℝ}
    (ha : F.ge a = ⊤) (ns : s.Nonempty)
    (hs : ∀ b, F.ge b ≠ ⊥ → ∃ t ∈ s, b ≤ t ∧ F.ge b ≤ F.ge t) :
    R.Sends F (s.sup' ns (fun t => R.strip a t (F.ge t))) := by
  apply R.sends_lower ha
  constructor
  · rintro _ ⟨b,rfl⟩
    dsimp only
    by_cases h : F.ge b = ⊥
    · obtain ⟨t,ht⟩ := ns
      rw [h, R.strip_bot]
      exact Finset.le_sup'_of_le _ ht (R.le_strip ..)
    obtain ⟨t,ht,j,k⟩ := hs b h
    exact Finset.le_sup'_of_le _ ht ((R.strip_mono_right a j _).trans (R.strip_mono a t k))
  · exact fun y hy => Finset.sup'_le _ _ fun t _ => hy (mem_range_self t)

theorem sends_finiteStep (h : F.FiniteStep) : R.Sends F (R.send F) := by
  obtain ⟨_,_,ha,ns,-,hs⟩ := grid h
  have k := sends_grid R ha ns hs
  rwa [k.send_eq]

theorem map_send_finiteStep (Q : Prism L p) (h : F.FiniteStep)
    (f : X → Y) (hsup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (hf : ∀ a t, a ≤ t → ∀ u, f (R.strip a t u) = Q.strip a t u) :
    f (R.send F) = Q.send F := by
  obtain ⟨a,_,ha,ns,lo,hs⟩ := grid h
  rw [(sends_grid R ha ns hs).send_eq, (sends_grid Q ha ns hs).send_eq,
    Finset.apply_sup'_eq_sup'_comp ns f hsup]
  exact Finset.sup'_congr ns rfl fun t ht => hf a t (lo t ht) _

end OAI.NumberTheory.Langlands.Prism
