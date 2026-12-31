module

public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Prescribing positive levels

Convenience score constructor; used for ramp scores (P1 restriction and motion).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score

open Filter Topology

variable {L : Type*} [CompleteLattice L]

/-- Optional positive-level score: the least nonnegative score with
`f t` contained in level `≥ t` for every positive t.
Returns 0 in case the data do not eventually vanish at +∞. -/
def ofPositive (f : ℝ → L) : Score L := by
  classical
  exact if h : ∀ᶠ t in atTop, f t = ⊥ then
    ofAntitone (fun t => if t < 0 then ⊤ else ⨆ s, ⨆ (_ : t < s), f s)
      (by
        intro a b hab
        dsimp only
        by_cases ha : a < 0
        · simp [ha]
        have hb : ¬ b < 0 := fun hb => ha (hab.trans_lt hb)
        rw [ite_eq_right ha, ite_eq_right hb]
        exact iSup₂_le fun s hs => le_iSup₂_of_le s (hab.trans_lt hs) le_rfl)
      (top_unique <| le_iSup_of_le (-1) (by simp))
      (by
        obtain ⟨t, ht⟩ := eventually_atTop.mp h
        refine bot_unique (iInf_le_of_le (max t 0) ?_)
        rw [ite_eq_right (le_max_right t 0).not_gt]
        exact iSup₂_le fun s hs => (ht s ((le_max_left t _).trans hs.le)).le)
  else 0

variable {f : ℝ → L} {t : ℝ}

theorem ofPositive_nonneg : 0 ≤ ofPositive f := by
  unfold ofPositive
  split
  · intro t
    rw [zero_def, ge_constant]
    split
    · next ht =>
      exact le_iInf₂ fun s hs => by simp [hs.trans_le ht]
    · exact bot_le
  · exact le_rfl

theorem gt_ofPositive (hf : ∀ᶠ t in atTop, f t = ⊥) (ht : 0 ≤ t) :
    (ofPositive f).gt t = ⨆ s, ⨆ (_ : t < s), f s := by
  rw [ofPositive, dite_eq_left hf, gt_ofAntitone]
  refine le_antisymm (iSup₂_le fun r hr => ?_) (iSup₂_le fun s hs => ?_)
  · rw [ite_eq_right (ht.trans hr.le).not_gt]
    exact iSup₂_le fun s hs => le_iSup₂_of_le s (hr.trans hs) le_rfl
  · obtain ⟨r, hr, hrs⟩ := exists_between hs
    refine le_iSup₂_of_le r hr ?_
    rw [ite_eq_right (ht.trans hr.le).not_gt]
    exact le_iSup₂_of_le s hrs le_rfl

theorem le_ge_ofPositive (hf : ∀ᶠ t in atTop, f t = ⊥) :
    f t ≤ (ofPositive f).ge t := by
  rw [ofPositive, dite_eq_left hf]
  refine le_iInf₂ fun s hs => ?_
  dsimp only
  split
  · exact le_top
  · exact le_iSup₂_of_le t hs le_rfl

theorem ofPositive_le {x : Score L} (hx : 0 ≤ x)
    (hf : ∀ t > 0, f t ≤ x.ge t) : ofPositive f ≤ x := by
  by_cases h : ∀ᶠ t in atTop, f t = ⊥
  · rw [le_iff_gt]
    intro t
    rcases lt_or_ge t 0 with ht|ht
    · have : ⊤ ≤ x.ge 0 := by simpa [zero_def] using hx 0
      exact le_top.trans (this.trans (x.ge_le_gt ht))
    · rw [gt_ofPositive h ht]
      exact iSup₂_le fun s hs => (hf s (ht.trans_lt hs)).trans (x.ge_le_gt hs)
  · rwa [ofPositive, dite_eq_right h]

theorem ofPositive_range {c : ℝ} (hc : 0 ≤ c) (hf : ∀ t, c < t → f t = ⊥) :
    (ofPositive f).InRange 0 c := by
  refine ⟨ofPositive_nonneg, ofPositive_le ?_ ?_⟩
  · intro t
    simp only [zero_def, ge_constant]
    split
    · rw [ite_eq_left (by exact le_trans ‹_› hc)]
    · exact bot_le
  · intro t _
    rw [ge_constant]
    split
    · exact le_top
    · exact (hf t (lt_of_not_ge ‹_›)).le

variable (hf : ∀ᶠ t in atTop, f t = ⊥) (hmono : AntitoneOn f (Set.Ici 0))
include hf hmono

theorem gt_ofPositive_le (ht : 0 ≤ t) : (ofPositive f).gt t ≤ f t := by
  rw [gt_ofPositive hf ht]
  exact iSup₂_le fun s hs => hmono ht (ht.trans hs.le) hs.le

theorem gt_ofPositive_eq [Ranked L] (ht : 0 ≤ t)
    (hc : ContinuousWithinAt (fun t => rk (f t)) (Set.Ioi t) t) :
    (ofPositive f).gt t = f t := by
  refine eq_of_le_of_rk_ge (gt_ofPositive_le hf hmono ht) ?_
  apply le_of_tendsto hc
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact rk_mono ((le_ge_ofPositive hf).trans ((ofPositive f).ge_le_gt hs))

theorem ge_ofPositive_eq [Ranked L] (ht : 0 < t)
    (hc : ContinuousWithinAt (fun t => rk (f t)) (Set.Iio t) t) :
    (ofPositive f).ge t = f t := by
  refine (eq_of_le_of_rk_ge (le_ge_ofPositive hf) ?_).symm
  apply ge_of_tendsto hc
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ht)] with s hs hs'
  exact rk_mono (((ofPositive f).ge_le_gt hs).trans (gt_ofPositive_le hf hmono hs'))

omit hf hmono

/-- Nice positive-level inputs; continuous rank, in particular
no distinction between strict and non-strict levels at positive scores. -/
structure Smooth [Ranked L] (f : ℝ → L) : Prop where
  tail : ∀ᶠ t in atTop, f t = ⊥
  anti : AntitoneOn f (Set.Ici 0)
  cont : ContinuousOn (fun t => rk (f t)) (Set.Ici 0)

theorem Smooth.gt [Ranked L] (hf : Smooth f) (ht : 0 ≤ t) :
    (ofPositive f).gt t = f t :=
  gt_ofPositive_eq hf.tail hf.anti ht ((hf.cont t ht).mono fun _ hu => ht.trans (le_of_lt hu))

theorem Smooth.ge [Ranked L] (hf : Smooth f) (ht : 0 < t) :
    (ofPositive f).ge t = f t :=
  ge_ofPositive_eq hf.tail hf.anti ht
    ((hf.cont t ht.le).continuousAt (Ici_mem_nhds ht)).continuousWithinAt

end OAI.NumberTheory.Langlands.Score
