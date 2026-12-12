module

public import OAI.Yamabe.TorusCap.Chambers.Wall
public import OAI.Yamabe.TorusCap.Chambers.Labels
public import OAI.Yamabe.Monopole.TorusTorsion
import OAI.Yamabe.TorusCap.Chambers.LabelFacts
import OAI.Yamabe.TorusCap.Chambers.DegreeTable

/-!
The vanishing and doubling comparisons in the chamber table determine the signed degree
relative to the primary chamber.
-/

namespace OAI

namespace Yamabe.TorusCap.Chambers
open Yamabe.Monopole Certificate

variable {t : TorusAngles} {c : Chamber}

/-! ## Live test -/

theorem le_floor (h : t ∈ c.cell) (hr : t.res = ∅) (w : Weight) (n : ℤ) :
    n ≤ c.floor w ↔ n < w.eval t := by
  constructor
  · intro hn
    refine lt_of_le_of_ne ((Int.cast_le.mpr hn).trans (h.2 w).1) (fun he => ?_)
    exact Finset.eq_empty_iff_forall_notMem.mp hr w (TorusAngles.mem_res.mpr ⟨n, he.symm⟩)
  · intro hn
    have : n < c.floor w + 1 := by exact_mod_cast hn.trans_le (h.2 w).2
    omega

theorem live_iff (h : t ∈ c.cell) (hr : t.res = ∅) :
    live c.floor = true ↔ NonzeroChamber t := by
  simp [live, le_floor h hr, eval_expand, Weight.coeff, NonzeroChamber, and_assoc,
    ← lt_sub_iff_add_lt', abs_lt]
  repeat' apply and_congr
  all_goals constructor <;> intro he <;> linarith only [he]

theorem doubled_iff (h : t ∈ c.cell) (hr : t.res = ∅) :
    0 ≤ c.floor (.inl (0, 1, 1)) ↔ t 2 < t 0 - t 1 := by
  simp [le_floor h hr, eval_expand, Weight.coeff]
  constructor <;> intro he <;> linarith only [he]

/-! ## Root factors -/

theorem roots_live (ht : t ∈ smallBox) (hl : NonzeroChamber t) :
    (t 2 = 0 ∧ t.roots = {2} ∧ t 2 < t 0 - t 1) ∨
    (0 < t 2 ∧ t.roots = ∅) := by
  rcases hl with ⟨hd, hdb, hdb', hc, _⟩
  have habs := abs_nonneg (t 3)
  have ha : t 0 ∈ Set.Ioo 0 (1 / 2) := ⟨by linarith, by linarith⟩
  have hb : t 1 ∈ Set.Ioo 0 (1 / 2) := ⟨by linarith, by linarith⟩
  have na : 0 ∉ t.roots := notMem_roots ha
  have nb : 1 ∉ t.roots := notMem_roots hb
  obtain ⟨_, _, ⟨hc₀, hc₁⟩, _⟩ := smallBox_iff.mp ht
  rcases eq_or_lt_of_le hc₀ with he | hp
  · have mem : 2 ∈ t.roots :=
      TorusAngles.mem_roots.mpr ⟨0, show 2 * t 2 = _ by rw [← he]; norm_num⟩
    refine Or.inl ⟨he.symm, ?_, by linarith only [hc, he]⟩
    ext i
    fin_cases i <;> simp [na, nb, mem]
  · have nc : 2 ∉ t.roots := notMem_roots ⟨hp, hc₁.trans_lt (by norm_num)⟩
    refine Or.inr ⟨hp, Finset.eq_empty_iff_forall_notMem.mpr fun i => ?_⟩
    fin_cases i
    · exact na
    · exact nb
    · exact nc

theorem color_eq (ht : t ∈ smallBox) (h : t ∈ c.cell) (hr : t.res = ∅) :
    color c.floor = 2 ^ t.roots.card * (degreeCoefficient t : ℤ) := by
  classical
  simp only [color, live_iff h hr, doubled_iff h hr, degreeCoefficient]
  by_cases hl : NonzeroChamber t
  · rcases roots_live ht hl with ⟨he, hr', hc⟩ | ⟨hp, hr'⟩
    · have : ¬ 0 < t 2 := by simp [he]
      simp [hl, this, hr', hc]
    · by_cases hc : t 2 < t 0 - t 1 <;> simp [hl, hp, hr', hc]
  · simp [hl]

/-! ## Active labels -/

variable {b : Chamber}

theorem incident (hb : Primary b) (ht : t ∈ smallBox) (hr : t.res = ∅)
    (hn : t.roots = ∅) (he : degreeCoefficient t = 1) : t ∈ b.cell := by
  obtain ⟨c, hc, hbc, _⟩ := hb t ht
  have : color c.floor = 1 := by simp [color_eq ht hc hr, hn, he]
  exact (hbc this) ▸ hc

theorem primary_incident (hb : Primary b) : active₂ ∈ b.cell :=
  incident hb (by rw [smallBox_iff]; dsimp [active₂]; norm_num)
    (res_labels₂ active₂_mem) roots_active₂ degreeCoefficient_active₂

/-- The active labels share a chamber. -/
public theorem active_transfer (k : ℕ) :
    ∃ c : Chamber, active₂ ∈ c.cell ∧ activeNew k ∈ c.cell := by
  obtain ⟨b, hb⟩ := exists_primary_chamber
  have h := activeNew_mem k
  exact ⟨b, primary_incident hb,
    incident hb h.1 (res_labelsNew h) (roots_activeNew k) (degreeCoefficient_activeNew k)⟩

/-! ## Transport -/

/-- From chamber degrees `d` obeying wall relations, and bare (unflagged)
degrees `bare` related to chamber degrees via the flag factors at labels,
conclude that the bare degrees for the new labels are given by the old
active one times explicit coefficients. Requires zero bare degree at
all old inactive labels. -/
public theorem transport (k : ℕ) (d : Chamber → ℤ) (bare : TorusAngles → ℤ)
    (wall : ∀ w : Wall, WallLaw w (fun i => d (w.sector i)))
    (euler : ∀ (c : Chamber) (t : TorusAngles), t ∈ c.cell → t.res = ∅ →
      d c = 2 ^ t.roots.card * bare t)
    (initial : ∀ t ∈ inactive₂, bare t = 0) :
    ∀ t ∈ labelsNew k, bare t = (degreeCoefficient t : ℤ) * bare active₂ := by
  obtain ⟨b, hb⟩ := exists_primary_chamber
  have hd : SatisfiesComparisons d := by
    refine ⟨wall, fun t ht c h => ?_⟩
    rw [euler c t h (res_labels₂ (Or.inr ht)), initial t ht, mul_zero]
  have hb₂ : d b = bare active₂ := by
    rw [euler b active₂ (primary_incident hb) (res_labels₂ active₂_mem)]
    simp [roots_active₂]
  intro t ht
  have hr := res_labelsNew ht
  obtain ⟨c, hc, _, he⟩ := hb t ht.1
  apply mul_left_cancel₀ (show (2 : ℤ) ^ t.roots.card ≠ 0 by positivity)
  rw [← euler c t hc hr, he d hd, color_eq ht.1 hc hr, hb₂, mul_assoc]

end Yamabe.TorusCap.Chambers

end OAI
