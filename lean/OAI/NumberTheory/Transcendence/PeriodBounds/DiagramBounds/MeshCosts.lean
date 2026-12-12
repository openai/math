module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.SlotGaps

/-! Paying costs through the finite mesh. A hypothesis on all sufficiently
fine nets per wire yields simultaneous eventual control without needing
a single mesh shared across choices of task. -/

@[expose] public noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

open OAI.NumberTheory.Transcendence.Schanuel Filter VolumeComparison Topology

variable {ι : Type} [Fintype ι] {J : Type*} {l : Filter J}
    {a ε d p ζ : ℝ} {f : J → Torus → ℝ}
    {fee : ι → J → Torus → ℝ}

/-- The single-wire delivery guarantee. -/
def Tip (l : Filter J) (f : J → Torus → ℝ) (a d : ℝ) :=
  ∃ r > 0, ∀ s, Net s r → ∀ q, Nearest s q →
    ∀ᶠ b in l, Excess (hue Bool) (fun θ => f b (q θ)) a d

lemma Tip.rate (h : Tip l f a d) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ s, Net s r → ∀ q, Nearest s q →
      ∀ᶠ b in l, Excess (hue Bool) (fun θ => f b (q θ)) a d := by
  obtain ⟨ρ,hρ,h⟩ := h
  filter_upwards [ge_mem_nhds hρ] with r hr
  intro s hs
  apply h
  intro x
  obtain ⟨y,hy,hxy⟩ := hs x
  exact ⟨y,hy,hxy.trans hr⟩

lemma tiny_tip (p : ℝ) (h : 0 < ζ) :
    ∃ d > 0, p*d ≤ ζ := by
  simpa using (exists_pos_mul_lt h p |>.imp fun d h => ⟨h.1,h.2.le⟩)

theorem mesh_run (hε : 0 < ε) (hp : 0 ≤ p)
    (close : ∃ r > 0, ∀ᶠ b in l, ∀ θ θ', dist θ θ' ≤ r → f b θ ≤ f b θ' + ε/16)
    (point : ∀ θ, ∀ᶠ b in l, f b θ ≤ p * ∑ i, fee i b θ + ε/4)
    (tip : ∀ i, Tip l (fee i) a d)
    (ha : p * (Fintype.card ι * a) ≤ ε/16)
    (hd : p * Fintype.card ι * d ≤ ζ) :
    ∀ᶠ b in l, Excess (hue Bool) (f b) (ε/2) ζ := by
  obtain ⟨r,hr,h⟩ := close
  have w := eventually_all.mpr (fun i => (tip i).rate)
  have pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have le : ∀ᶠ x in 𝓝 (0 : ℝ), x ≤ r := ge_mem_nhds hr
  obtain ⟨ρ,hρ,hρr,wh⟩ := (pos.and ((le.and w).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨s,hs⟩ := exists_net (X := Torus) hρ
  obtain ⟨q,hq⟩ := hs.nearest
  filter_upwards [eventually_all.mpr (fun i => wh i _ hs _ hq), h,
    (eventually_all_finset s).mpr fun θ _ => point θ] with b cost c pt
  have u := (Excess.sum (s := Finset.univ) (fun i _ => cost i)).mul hp
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at u
  refine (u.add (.const _ (ε/4 + ε/16))).mono ?_ (by linarith) (by rwa [add_zero, ← mul_assoc])
  intro θ
  refine (c θ (q θ) ?_).trans ?_
  · rw [dist_comm]
    exact (hs.dist_nearest hq θ).trans hρr
  · rw [← add_assoc]
    exact add_le_add (pt _ (hq θ).1) le_rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
