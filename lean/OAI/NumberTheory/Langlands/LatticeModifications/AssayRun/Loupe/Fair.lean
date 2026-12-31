module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Loupe.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusSpec

/-!

# Exchange with exact units

Width-free. At a calibrated loupe, the leading-term mass (sample unit),
costs (zero-score normalization), gauge (boosts), and rank unit
are all accurate: ratio with the MS exact formulas.
Through a fixed design, hence even a.e. in Era via epochs.
The ratios work simultaneously for all words in the inventory;
schedules can be varying.

See also the station certificates including changes of density convention.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open Filter _root_.Topology

namespace Loupe

variable {I : Type} {L : Loupe I}
variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F) (q : Gears)

-- Formula uses calibrated scanner density (not its finite approximation)
-- as in Gears.actualCost.
section

variable (L) (i : I)

def exactMass (A : Badges) : ℝ := ∏ b ∈ A, (L.microscope b i).actualMass

def exactCosts (A : Badges) : ℝ := ∏ b ∈ A, q.actualCost S b.chip (L.microscope b i)

def exactGauge (A : Badges) (s : Schedule S.clock) (v : ℕ → Badge) : ℝ :=
  ∏ z ∈ A.slots, S.actualBoost (s.ratio (v z)) (v z).chip (L.microscope (v z) i)

def exactUnit (A : Badges) (s : Schedule S.clock) (v : ℕ → Badge) : ℝ :=
  L.exactGauge S i A s v * L.exactCosts S q i A



/-- Accuracy at this year, for any subset and its slotwise fastest.
The gauge ratio is valid even at arbitrary assignments from the pool.
So one may also compare a gauge even when not presented by
the word one is considering. -/
@[mk_iff] structure Fair (s : Schedule S.clock) (ε : ℝ) : Prop where
  mass : ∀ A ⊆ L.pool,
    dist (L.exactMass i A / (L.letters A i).mass) 1 < ε
  cost : ∀ A ⊆ L.pool, dist (L.exactCosts S q i A / L.costs i q A) 1 < ε
  boost : ∀ A ⊆ L.pool, ∀ v : ℕ → Badge, (∀ z ∈ A.slots, v z ∈ L.pool) →
    dist (L.exactGauge S i A s v / L.gauge i q A s v) 1 < ε
  rank : ∀ A ⊆ L.pool, ∀ v, L.First i A v →
    dist (L.exactUnit S q i A s v / L.rankUnit i q A s) 1 < ε

end

variable {S q}

/-- A product estimate allowing all assignments from a finite inventory. -/
private lemma accuracy {u : Filter I} {B : Finset Badge} (t : Finset ℕ)
    {x y : Badge → I → ℝ} (h : ∀ b ∈ B, Tendsto (fun i => x b i / y b i) u (𝓝 1))
    {c d : I → ℝ} (k : Tendsto (fun i => c i / d i) u (𝓝 1))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in u, ∀ v : ℕ → Badge, (∀ z ∈ t, v z ∈ B) →
      dist ((∏ z ∈ t, x (v z) i) * c i / ((∏ z ∈ t, y (v z) i) * d i)) 1 < ε := by
  have a : ∀ᶠ i in u, ∀ v : t → B,
      dist ((∏ z ∈ t.attach, x (v z) i / y (v z) i) * (c i / d i)) 1 < ε := by
    refine eventually_all.mpr fun v => ?_
    have m := (tendsto_finsetProd t.attach fun z _ => h _ (v z).2).mul k
    rw [Finset.prod_const_one, mul_one] at m
    exact Metric.tendsto_nhds.mp m ε he
  refine a.mono fun i w v hv => ?_
  rw [mul_div_mul_comm, ← Finset.prod_div_distrib,
    ← t.prod_attach (fun z => x (v z) i / y (v z) i)]
  exact w (fun z => ⟨_,hv _ z.2⟩)

private lemma subsets {B : Badges} {u : Filter I} {p : Badges → I → Prop} :
    (∀ᶠ i in u, ∀ A ⊆ B, p A i) ↔ ∀ A ⊆ B, ∀ᶠ i in u, p A i := by
  simpa only [Finset.mem_powerset] using (eventually_all_finset (p := p) (l := u) B.powerset)

/-- For any tolerance and even a moving schedule, accuracy at a.e. year. -/
lemma Calibrated.fair {f} (h : L.Calibrated f)
    (hq : q.Standard S) (s : I → Schedule S.clock) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in L.f, L.Fair S q i (s i) ε := by
  have hcost A (ha : A ⊆ L.pool) :
      Tendsto (fun i => L.exactCosts S q i A / L.costs i q A) L.f (𝓝 1) := by
    simp only [exactCosts, costs, ← Finset.prod_div_distrib]
    simpa only [Finset.prod_const_one] using
      tendsto_finsetProd A (fun b hb => (h.big b (ha hb)).actualCost hq b.chip)
  have boost := fun b hb =>
    (h.big b hb).actualBoost hq b.chip (fun i => (s i).ratio_pos b)
  simp only [fair_iff, eventually_and, subsets]
  refine ⟨?_, fun A ha => Metric.tendsto_nhds.mp (hcost A ha) _ he, ?_, ?_⟩
  · intro A ha
    simp only [exactMass, letters, Sigils.mass_withZoom, Badges.mass, ← Finset.prod_div_distrib]
    have t := tendsto_finsetProd A (fun b hb => (h.big b (ha hb)).actualMass)
    rw [Finset.prod_const_one] at t
    exact Metric.tendsto_nhds.mp t _ he
  · intro A _
    simpa only [mul_one, exactGauge, gauge] using
      accuracy A.slots boost (c := fun _ => 1) (d := fun _ => 1)
        (by simp only [div_one]; exact tendsto_const_nhds) he
  · intro A ha
    refine (accuracy A.slots boost (hcost A ha) he).mono fun i pass v hv => ?_
    rw [exactUnit, unit_eq hv]
    exact pass v (fun z hz => ha (Badges.mem_atSlot.mp (hv z hz).1).1)

end Loupe
end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun
