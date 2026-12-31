module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Premium

/-!
# Clearing center expenses

Once *all* center choices are fixed, pick a common sufficiently small rate beforehand, to work for every pose and layout (and any offer overhead).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clearance

open Wall Mandate Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {D : Domain S.clock} {P : Site l y} {G : Face}
variable {s : Stage l} {I : Type*}


/-- A rate small enough to handle a given center (given by its costumes)
on a given domain. -/
structure Rate (D : Domain S.clock) (s : Stage l) (v : I → s.shape.Panel → ℝ)
    (κ r : ℝ) : Prop where
  pos : 0 < r
  aperture : 0 < κ
  cost : ∀ i, r * ∑ j, |v i (s.panel.symm j)| ≤ D.σ
  room : ∃ δ > 0, D.Buffered δ ∧ r / κ * panelFactor S.Leg ≤ D.σ * δ

variable {v : I → s.shape.Panel → ℝ} {κ r : ℝ}

lemma Domain.Good.rate [Finite I] (d : D.Good) (hk : 0 < κ) :
    ∀ᶠ r in 𝓝[>] 0, Rate D s v κ r := by
  obtain ⟨δ,dp,b⟩ := Domain.Good.buffer d (fun _ => Nat.zero_lt_succ _)
  have c : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i, r * ∑ j, |v i (s.panel.symm j)| ≤ D.σ := by
    rw [eventually_all]
    intro i
    exact (continuousAt_id.mul continuousAt_const).eventually
      (ge_mem_nhds (by simpa using d.pos))
  have z : ∀ᶠ r in 𝓝 (0:ℝ), r / κ * panelFactor S.Leg ≤ D.σ * δ :=
    ((continuousAt_id.div_const κ).mul continuousAt_const).eventually
      (ge_mem_nhds (by simpa using mul_pos d.pos dp))
  filter_upwards [self_mem_nhdsWithin,(c.and z).filter_mono nhdsWithin_le_nhds]
    with r rp ⟨c,z⟩
  exact ⟨rp,hk,c,δ,dp,b,z⟩

lemma Rate.pay (R : Rate D s v κ r)
    (d : D.Good) (hp : P.Good)
    (hs : P.s.q.shape = s.q)
    (hg : G ⊆ P.F) (hc : ∀ i ∈ G, P.t.colors i ∈ D.K)
    (j : G) {w : G → ℚ}
    (h : Load S.clock D.σ (fun i : G => P.t.colors i.val) w) :
    s.shape.ValidWidth
      (s.arrange (P.span G (fun i => w i)) - (r / κ) • s.shape.principal) ∧
    ∃ u : I → G → ℝ, ∀ i,
      s.arrange (P.span G (u i)) = v i ∧ ∀ i', |r * u i i'| ≤ w i' := by
  constructor
  · obtain ⟨δ,dp,b,c⟩ := R.room
    apply b.debit hp hs hg hc _ (div_pos R.pos R.aperture).le
    · exact c.trans (mul_le_mul_of_nonneg_right (h.width_sum d.pos j) dp.le)
    · exact lt_of_le_not_ge (fun i => d.pos.le.trans (h.base i)) fun e =>
        (d.pos.trans_le (h.base j)).not_ge (e j)
  · choose u e c using fun i =>
      h.lift_vector d.pos (fun j => v i (s.panel.symm j)) R.pos (R.cost i)
    refine ⟨u, fun i => ⟨?_, c i⟩⟩
    change ∀ i, P.span G (u i) = _ at e
    rw [e i]
    ext k
    exact congrArg (v i) (s.panel.symm_apply_apply k)

end OAI.NumberTheory.Langlands.LatticeModifications.Clearance
