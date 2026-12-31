module

public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Tollway

/-! # Upper stock restoring the width -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Airspace

open Worth Wall Wall.Duo Campaign Filter _root_.Topology AG Sampling

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {s : Spire l} {Ω : Set (Offset S.n F)} {hΩ : Ω.Nonempty}
  {a : Airspace s} {P : Dome (l.imprint hΩ) a.fan} {n : ℕ}

attribute [local instance] imprintAction duoAction

variable {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}
  {E : Type*} [Lattice E] [Ranked E] [Lowers E] [OrderBot E]
  {r : Station I l y} {A : Badges} {v : Viewport U}
  {H : Surface (U.Sky (r.poses A)) E} {Z : Finset ℕ} {M : Layout l y Z}
  {k : Mask S}

open ClockData.PeakWidth
variable [Roofs]

def Restores (a : Airspace s) (w : a.shape.duo.Panel → ℝ) (z : S.clock.PeakWidth) : Prop :=
  -a.shape.signed (Duo.sumWave w) = a.rows (total z)

structure Stocked (a : Airspace s) (P : Dome (l.imprint hΩ) a.fan)
    (n : ℕ) (k : Mask S) (z : S.clock.PeakWidth) (d : P.Fees) (c : ℝ) : Prop where
  bright : a.Bright P n (ap z) d
  issues (w) : a.Restores w z →
    ∀ δ > 0, ∃ q : a.Desk P, q.Ask n 1 w (ap z) d 0 ∧
      ∃ cost ≤ c * a.shape.duo.dim.factorial + δ, q.Trades n k cost

variable {z : S.clock.PeakWidth}

omit [Roofs] in
lemma Office.restores (o : a.Office r A v H M)
    (totalEq : total z = S.clock.bleed (r.s0.dab r.x ⊤ A)) :
    a.Restores o.weights z :=
  (o.axis.restore ⊤).trans (congrArg a.rows totalEq).symm

variable [SteadyRoofs] [BrowseRoofs] [RadialRoofs] [HaveLandings]

lemma Stocked.tail {d c} (o : a.Office r A v H M)
    (totalEq : total z = S.clock.bleed (r.s0.dab r.x ⊤ A))
    (hk : ↑k ⊆ Ω) (h : a.Stocked P n k z d c) :
    TailLE (o.bid P n k (ap z) d) ⊥ (r.s0.sigma A * c) := by
  intro t ht
  let f : ℝ := a.shape.duo.dim.factorial
  have pf : 0 < f := by unfold f; positivity
  have ps := r.s0.sigma_pos A
  have tend : Tendsto (fun δ => t * (r.s0.sigma A / f * (c*f + δ)))
      (𝓝[>] 0) (𝓝 (t * (r.s0.sigma A * c))) := by
    have t0 : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    rw [show r.s0.sigma A * c = (r.s0.sigma A / f * (c*f + 0)) by field_simp; ring]
    exact ((t0.const_add (c*f)).const_mul _).const_mul _
  refine ge_of_tendsto tend (eventually_mem_nhdsWithin.mono fun δ hδ => ?_)
  obtain ⟨q,ask,_,le,tr⟩ := h.issues _ (o.restores totalEq) δ hδ
  exact ((ask.tail_bot o tr hk).mono
    (mul_le_mul_of_nonneg_left le (div_pos ps pf).le)) t ht

end OAI.NumberTheory.Langlands.LatticeModifications.Airspace
