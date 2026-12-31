module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rows
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Faster

/-!
# One priced leaf

A `LeafJob` just collects a few parameters of a leaf wave convenient
to keep bundled. `Route` is an input trajectory on each row.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {Leg : Type} {c : ClockData Leg}

/-- Leaf experiment parameters. -/
structure LeafJob (h : Chassis c) where
  x : Chip
  m : Micro
  l : m.Leaf
  score : ℝ


open Real

namespace Chassis

variable [Fintype Leg] (h : Chassis c) (x : Chip) (m : Micro)

/-- Sum of displayed rate × amplitude × recut contraction factor.
Controls total moment movement. -/
def aperture (l : m.Leaf) :=
  ∑ r, h.wt x m l r * x.leafAmp m l * exp (-h.shift m l r)

lemma aperture_nonneg (l : m.Leaf) : 0 ≤ h.aperture x m l :=
  Finset.sum_nonneg fun _ _ => by positivity

end Chassis

namespace LeafJob

variable {h : Chassis c} (j : LeafJob h)

abbrev Row := h.Row j.m j.l

abbrev Axis (r : j.Row) := h.Axis j.m j.l r

abbrev Route (p : Nat.Primes) := (r : j.Row) → Traj p (j.Axis r)

def amp := j.x.leafAmp j.m j.l

lemma amp_pos : 0 < j.amp := Chip.leafAmp_pos ..

positivity_by LeafJob.amp _ using amp_pos

def mass := j.m.tail * exp (-j.score)

lemma mass_pos : 0 < j.mass := by unfold mass; positivity

positivity_by LeafJob.mass _ using mass_pos

abbrev shift := h.shift j.m j.l

variable [Fintype Leg]

abbrev rate := h.rate j.x j.m j.l

abbrev wt := h.wt j.x j.m j.l

lemma wt_eq (r : j.Row) : j.wt r = j.m.M ^ 2 * (j.rate r).val := rfl

lemma wt_pos (r : j.Row) : 0 < j.wt r := h.wt_pos ..

abbrev aperture := h.aperture j.x j.m j.l

lemma aperture_nonneg : 0 ≤ j.aperture := h.aperture_nonneg ..

lemma aperture_eq : j.aperture = ∑ r, j.wt r * j.amp * exp (-j.shift r) := rfl

end LeafJob
end OAI.NumberTheory.Langlands.LatticeModifications


/-!
## Regime of sweep estimates

`FastJobs` allows a family of jobs (leaf count varying) along the
ultrafilter. We need no relative-speed hypothesis; what matters is
summability of small errors and boundedness of the total aperture.
-/


namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Filter Topology

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
variable {I : Type*} {ι : I → Type} [∀ i, Fintype (ι i)]

structure FastJobs (U : UFrame I) (J : ∀ i, ι i → LeafJob h) : Prop where
  small : Tendsto (fun i => ∑ j, ((J i j).m.lg ^ 2)⁻¹) U.f (𝓝 0)
  aperture : ∃ C : ℝ, ∀ᶠ i in U.f, ∑ j, (J i j).aperture ≤ C
  uniform (t : Chip → ℝ) :
    ∀ᶠ i in U.f, ∀ j, t (J i j).x ≤ (J i j).m.M ∧ |(J i j).score| ≤ (J i j).m.lg

variable {U : UFrame I} {J : ∀ i, ι i → LeafJob h}

/-- Transfer an estimate valid at fixed chip and sufficiently high speeds
to an estimate for every job. -/
lemma FastJobs.all (hj : FastJobs U J) (P : LeafJob h → Prop)
    (hP : ∀ x, ∀ᶠ m in comap Micro.M atTop,
      ∀ l : m.Leaf, ∀ s, |s| ≤ m.lg → P ⟨x,m,l,s⟩) :
    ∀ᶠ i in U.f, ∀ j, P (J i j) := by
  have ht : ∀ x, ∃ t, ∀ m : Micro, t ≤ m.M → ∀ l s, |s| ≤ m.lg → P ⟨x,m,l,s⟩ := by
    intro x
    obtain ⟨S,hS,hPS⟩ := hP x
    obtain ⟨t,ht⟩ := mem_atTop_sets.mp hS
    exact ⟨t, fun _ h => hPS (ht _ h)⟩
  choose t ht using ht
  filter_upwards [hj.uniform t] with i hi
  exact fun j => ht _ _ (hi j).1 _ _ (hi j).2

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
