module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Run
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Retaining labels

Given a supply of places of the sampled mass, suppose the mass at each
coarse label is ≤ 20 times the reciprocal label count. Then enough
coarse labels still have mass ≥ 10/R to find among them a row frame.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open ArithmeticGeometry.Langlands

open Real _root_.Filter Finset
open scoped Classical

/-- Room to retain at cost c (ground degree) and count n (coarse degree). -/
@[expose] public def Room (p : Pace) (c n : ℝ) : Prop :=
  n * (10 / p.R) + exp (-2*p.η) * 20 ≤ exp (-p.η) / c

public theorem Rush.room {p : ℕ → Pace} (h : Rush p)
    {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∀ᶠ i in U.f, Room (p i) c (exp (B*((p i).s + 2 : ℝ))) := by
  unfold Room
  growth unfold [Pace.R] [h.t,h.s,h.η,h.st,h.ηs,hc]

public theorem Room.mono {p : Pace} {c n m : ℝ} (h : Room p c n) (hl : m ≤ n) :
    Room p c m :=
  le_trans (add_le_add (mul_le_mul_of_nonneg_right hl
    (div_nonneg (by norm_num) p.Rpos.le)) le_rfl) h

variable {G K A V : Type} [Group G] [TopologicalSpace G]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [Group A] [Fintype A] {p : Pace} {c : ℝ}

private theorem dense (P : A → Prop)
    (room : Room p c (Fintype.card A))
    (s : Finset V) (label : V → A) (w : V → ℝ)
    (support : ∀ v ∈ s, P (label v))
    (mass : exp (-p.η) / c ≤ ∑ v ∈ s, w v)
    (cap : ∀ a, ∑ v ∈ s with label v = a, w v ≤ 20 / Fintype.card A) :
    ∃ t : Finset A, (∀ a ∈ t, P a) ∧ exp (-2*p.η) * Fintype.card A ≤ t.card ∧
      ∀ a ∈ t, 10 / p.R ≤ ∑ v ∈ s with label v = a, w v := by
  let W (a : A) := ∑ v ∈ s with label v = a, w v
  let t := univ.filter (fun a => 10 / p.R ≤ W a)
  have mem {a} : a ∈ t ↔ 10 / p.R ≤ W a := by simp [t]
  have pos : 0 < 10 / p.R := div_pos (by norm_num) p.Rpos
  have sub : ∀ a ∈ t, P a := by
    intro a ha
    have nonempty : (s.filter (label · = a)).Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro hn
      have z : W a = 0 := by simp [W,hn]
      exact (pos.trans_le (mem.mp ha)).ne z.symm
    obtain ⟨v,hv⟩ := nonempty
    obtain ⟨hv',rfl⟩ := mem_filter.mp hv
    exact support v hv'
  have bound : ∑ v ∈ s, w v ≤ Fintype.card A * (10 / p.R) + t.card * (20 / Fintype.card A) := by
    calc
      _ = ∑ a, W a := by simp [W,sum_filter]; rw [sum_comm]; simp
      _ ≤ ∑ a : A, (10 / p.R + if a ∈ t then 20 / (Fintype.card A:ℝ) else 0) := by
        apply sum_le_sum
        intro a _
        split
        · exact (cap a).trans (le_add_of_nonneg_left pos.le)
        · rename_i ha
          rw [add_zero]
          exact le_of_not_ge (mem.not.mp ha)
      _ = _ := by simp [sum_add_distrib]
  have ge := le_of_add_le_add_left (room.trans (mass.trans bound))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at ge
  have density : exp (-2*p.η) * Fintype.card A ≤ t.card := by linarith
  exact ⟨t,sub,density,fun _ ha => mem.mp ha⟩

public theorem retain {R : Rows G K} {H : OpenSubgroup G} (sharp : Sharp R H p) (f : G →* A)
    (room : Room p c (Fintype.card A))
    (s : R.ι → Finset V) (label : V → A) (w : V → ℝ)
    (support : ∀ j, ∀ v ∈ s j, ∃ g, f g = label v ∧ g * (R.frame j)⁻¹ ∈ H)
    (mass : ∀ j, exp (-p.η) / c ≤ ∑ v ∈ s j, w v)
    (cap : ∀ j a, ∑ v ∈ s j with label v = a, w v ≤ 20 / Fintype.card A) :
    ∃ g : R.ι → G, ApproxBasis (R.row ∘ g) p.s ∧
      ∀ i, ∃ j, 10 / p.R ≤ ∑ v ∈ s j with label v = f (g i), w v := by
  choose t sub density min using fun j =>
    dense (fun a => ∃ g, f g = a ∧ g * (R.frame j)⁻¹ ∈ H)
      room (s j) label w (support j) (mass j) (cap j)
  obtain ⟨g,gt,hg⟩ := sharp A f t sub density
  exact ⟨g,hg,fun i => (gt i).imp (fun j => min j _)⟩

public theorem Room.mass {n : ℝ} (h : Room p c n) (hn : 1 ≤ n) :
    10 / p.R ≤ exp (-p.η) / c := by
  have := h.mono hn
  rw [Room, one_mul] at this
  exact le_trans (le_add_of_nonneg_right (by positivity)) this

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
