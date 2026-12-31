module

public import OAI.NumberTheory.Langlands.RankLimit
public import Mathlib.Topology.Instances.EReal.Lemmas
import OAI.NumberTheory.Langlands.UFrame.Saturation
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Relaxation along a rank ultralimit

An arbitrary EReal-valued function relaxes to an upper semicontinuous
function with optimal representatives.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter Topology

variable {I : Type*} {U : UFrame I}

/-- For a countably incomplete ultrafilter, the set of attainable limits is closed. -/
theorem UFrame.closed_attainable {A : I → Type*} [∀ i, Nonempty (A i)]
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (U : UFrame I) [U.CI] (F : ∀ i, A i → X) :
    IsClosed {x | ∃ a : ∀ i, A i, Tendsto (fun i => F i (a i)) U.f (𝓝 x)} := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨s, hs⟩ := (𝓝 x).exists_antitone_basis
  have h (n : ℕ) : ∀ᶠ i in U.f, ∃ a, ∀ k < n, F i a ∈ s k := by
    obtain ⟨o, ho, hopen, hx'⟩ := mem_nhds_iff.mp (hs.mem n)
    obtain ⟨y, hy, a, ha⟩ := mem_closure_iff.mp hx o hopen hx'
    filter_upwards [ha.eventually (hopen.eventually_mem hy)] with i hi
    exact ⟨a i, fun _ hk => hs.antitone hk.le (ho hi)⟩
  obtain ⟨a, ha⟩ := U.saturation_nat h
  exact ⟨a, hs.toHasBasis.tendsto_right_iff.mpr fun n _ => ha n⟩

namespace RankLimit

variable {L : I → Type*} {c : I → ℝ} {M : Type*}
  [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
  [Lattice M] [BoundedOrder M] [Ranked M]
  (q : RankLimit U L c M) (f : ∀ i, L i → EReal)

/-- Largest limit over representatives (if surjective, countably incomplete). -/
def envelope (y : M) : EReal :=
  sSup {z | ∃ x, q x = y ∧ Tendsto (fun i => f i (x i)) U.f (𝓝 z)}

theorem le_envelope (x : ∀ i, L i) {z} (h : Tendsto (fun i => f i (x i)) U.f (𝓝 z)) :
    z ≤ q.envelope f (q x) :=
  le_sSup (s := {z | ∃ w, q w = q x ∧ Tendsto (fun i => f i (w i)) U.f (𝓝 z)}) ⟨x, rfl, h⟩

private def profile (x : ∀ i, L i) : Set (ℝ × EReal) :=
  {p | ∃ w, rdist (q x) (q w) = p.1 ∧ Tendsto (fun i => f i (w i)) U.f (𝓝 p.2)}

private theorem profile_zero (x : ∀ i, L i) (z : EReal) :
    (0, z) ∈ profile q f x ↔
      ∃ w, q w = q x ∧ Tendsto (fun i => f i (w i)) U.f (𝓝 z) :=
  exists_congr fun _ => and_congr (rdist_eq_zero.trans eq_comm) Iff.rfl

variable [U.CI]

private theorem profile_closed (x : ∀ i, L i) : IsClosed (profile q f x) := by
  let F (i : I) (y : L i) := (c i * rdist (x i) y, f i y)
  have eq : profile q f x =
      {p | ∃ w : ∀ i, L i, Tendsto (fun i => F i (w i)) U.f (𝓝 p)} := by
    ext ⟨r, z⟩
    constructor
    · rintro ⟨w, h, hz⟩
      change _ = r at h
      subst r
      exact ⟨w, (q.tendsto_rdist x w).prodMk_nhds hz⟩
    · rintro ⟨w, hw⟩
      rw [nhds_prod_eq] at hw
      exact ⟨w, tendsto_nhds_unique (q.tendsto_rdist x w) hw.fst, hw.snd⟩
  rw [eq]
  exact U.closed_attainable F

variable (hq : Function.Surjective q)
include hq

theorem attains_envelope (y : M) :
    ∃ x, q x = y ∧ Tendsto (fun i => f i (x i)) U.f (𝓝 (q.envelope f y)) := by
  obtain ⟨x, rfl⟩ := hq y
  let s := {z | ∃ w, q w = q x ∧ Tendsto (fun i => f i (w i)) U.f (𝓝 z)}
  suffices sSup s ∈ s from this
  refine IsClosed.sSup_mem ?_ ?_
  · let F := U.ultra.map (fun i => f i (x i))
    exact ⟨F.lim, x, rfl, F.le_nhds_lim⟩
  · rw [show s = (fun z => (0, z)) ⁻¹' profile q f x from
      Set.ext (fun z => (q.profile_zero f x z).symm)]
    exact (q.profile_closed f x).preimage (by fun_prop)

theorem usc_envelope (y : M) {z : EReal} (h : q.envelope f y < z) :
    ∃ ε > 0, ∀ y', rdist y y' < ε → q.envelope f y' < z := by
  obtain ⟨x, rfl⟩ := hq y
  let s := Prod.fst '' (profile q f x ∩ Prod.snd ⁻¹' Set.Ici z)
  have hs : IsClosed s := isClosedMap_fst_of_compactSpace _
    ((q.profile_closed f x).inter (isClosed_Ici.preimage continuous_snd))
  have h0 : 0 ∈ sᶜ := by
    rintro ⟨⟨r, u⟩, ⟨hp, hz⟩, he⟩
    change r = 0 at he
    subst r
    obtain ⟨w, hw, ht⟩ := (q.profile_zero f x u).mp hp
    have hb := q.le_envelope f w ht
    rw [hw] at hb
    exact h.not_ge (le_trans hz hb)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hs.isOpen_compl 0 h0
  refine ⟨ε, hε, fun y' hr => lt_of_not_ge fun hz => ?_⟩
  apply (show rdist (q x) y' ∈ sᶜ from hb (by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (rdist_nonneg _ _)]))
  obtain ⟨w, rfl, ht⟩ := q.attains_envelope f hq y'
  exact ⟨(_, _), ⟨⟨w, rfl, ht⟩, hz⟩, rfl⟩

end RankLimit

end OAI.NumberTheory.Langlands
