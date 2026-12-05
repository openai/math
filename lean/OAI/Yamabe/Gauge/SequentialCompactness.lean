module

public import Mathlib.Topology.Sequences
public import OAI.Yamabe.Degree.IsolatedClusters
public import OAI.Yamabe.Gauge.AffineAction

namespace OAI

/-!
# Sequential ultralimit criterion

`Degree.upperCompact_iff_ultraSeq` tests upper compactness via sequences and ultrafilters.

`AffineAction.upperCompact_iff` tests upper compactness on the quotient via regauging sequences.
-/

set_option autoImplicit false

public section
open Set Filter Topology
namespace Yamabe.Gauge.AffineAction

private theorem exists_lift_tendsto {M N I : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [FirstCountableTopology M] [T1Space N]
    {p : M → N} (hc : Continuous p) (ho : IsOpenMap p)
    {x : I → M} {l : Filter I} {m : M}
    (ht : Tendsto (fun i => p (x i)) l (𝓝 (p m))) :
    ∃ y : I → M, (∀ i, p (x i) = p (y i)) ∧ Tendsto y l (𝓝 m) := by
  obtain ⟨s, hs⟩ := (𝓝 m).exists_antitone_basis
  have ex (i : I) : ∃ y, p (x i) = p y ∧ ∀ n, p (x i) ∈ p '' s n → y ∈ s n := by
    by_cases h : p (x i) = p m
    · exact ⟨m, h, fun n _ => mem_of_mem_nhds (hs.mem n)⟩
    let t := {n | p (x i) ∈ p '' s n}
    by_cases hn : t.Nonempty
    · have hb : BddAbove t := by
        obtain ⟨k, hk⟩ := hs.mem_iff.mp (hc.continuousAt (compl_singleton_mem_nhds (Ne.symm h)))
        refine ⟨k, fun n hnt => le_of_not_ge (fun hkn => ?_)⟩
        obtain ⟨y, hy, he⟩ := hnt
        exact hk (hs.antitone hkn hy) he
      obtain ⟨y, hy, he⟩ := Nat.sSup_mem hn hb
      exact ⟨y, he.symm, fun n hnt => hs.antitone (le_csSup hb hnt) hy⟩
    · exact ⟨x i, rfl, fun n hnt => (hn ⟨n, hnt⟩).elim⟩
  choose y he hy using ex
  refine ⟨y, he, hs.tendsto_right_iff.mpr ?_⟩
  intro n _
  filter_upwards [ht.eventually_mem (ho.image_mem_nhds (hs.mem n))] using fun i hi => hy i n hi

end Yamabe.Gauge.AffineAction

namespace Yamabe.Degree

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
  {k : P → Set X} {p : P}

theorem UpperCompact.exists_tendsto (h : UpperCompact k p)
    {I : Type*} (U : Ultrafilter I) {t : I → P} {x : I → X}
    (ht : Tendsto t U (𝓝 p)) (hx : ∀ᶠ i in (U : Filter I), x i ∈ k (t i)) :
    ∃ y ∈ k p, Tendsto x U (𝓝 y) := by
  have hu : (Ultrafilter.map x U : Filter X) ≤ 𝓝ˢ (k p) := by
    intro w hw
    obtain ⟨v, ho, hkv, hvw⟩ := mem_nhdsSet_iff_exists.mp hw
    change ∀ᶠ i in (U : Filter I), x i ∈ w
    filter_upwards [ht.eventually (h.2 v ho hkv), hx]
    exact fun i hv hi => hvw (hv hi)
  by_contra! hn
  refine Ultrafilter.disjoint_iff_not_le.mp ?_ hu
  rw [h.1.disjoint_nhdsSet_right]
  exact fun y hy => Ultrafilter.disjoint_iff_not_le.mpr (hn y hy)

theorem upperCompact_iff_ultraSeq [FirstCountableTopology P]
    [TopologicalSpace.PseudoMetrizableSpace X] :
    UpperCompact k p ↔
      ∀ (U : Ultrafilter ℕ) (t : ℕ → P) (x : ℕ → X), Tendsto t U (𝓝 p) →
        (∀ᶠ n in (U : Filter ℕ), x n ∈ k (t n)) → ∃ y ∈ k p, Tendsto x U (𝓝 y) := by
  refine ⟨fun h U _ _ => h.exists_tendsto U, ?_⟩
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  intro H
  constructor
  · rw [isCompact_iff_isSeqCompact]
    intro x hx
    obtain ⟨y, hy, ht⟩ := H U (fun _ => p) x tendsto_const_nhds (Eventually.of_forall hx)
    exact ⟨y, hy, (ht.mapClusterPt.mono (Ultrafilter.of_le _)).tendsto_subseq⟩
  · intro s hs hk
    by_contra! hn
    obtain ⟨t, ht, ht'⟩ := exists_seq_forall_of_frequently hn
    choose x hx hx' using fun n => not_subset.mp (ht' n)
    obtain ⟨y, hy, hl⟩ := H U t x (ht.mono_left (Ultrafilter.of_le _)) (Eventually.of_forall hx)
    obtain ⟨n, hn⟩ := (hl.eventually_mem (hs.mem_nhds (hk hy))).exists
    exact hx' n hn

end Yamabe.Degree

namespace Yamabe.Gauge.AffineAction
open Degree

variable {G X : Type*} [Group G] [TopologicalSpace G] [Manifolds.Space G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (a : AffineAction G X)

theorem tendsto_q_iff [T1Space a.OrbitSpace] {I : Type*} {l : Filter I} {x : I → X} {y : X} :
    Tendsto (fun i => a.orbitProjection (x i)) l (𝓝 (a.orbitProjection y)) ↔
      ∃ g : I → G, Tendsto (fun i => a.act (g i) (x i)) l (𝓝 y) := by
  constructor
  · intro h
    obtain ⟨z, hz, ht⟩ := exists_lift_tendsto a.continuous_q a.isOpenMap_q h
    choose g hg using fun i => a.q_eq_q.mp (hz i)
    exact ⟨g, by simpa only [hg] using ht⟩
  · rintro ⟨g, ht⟩
    simpa only [Function.comp_def, a.q_act] using (a.continuous_q.tendsto _).comp ht

variable {P : Type*} [TopologicalSpace P] {k : P → Set X} {p : P}

theorem exists_tendsto_act [T1Space a.OrbitSpace]
    (h : UpperCompact (fun t => a.orbitProjection '' k t) p)
    {I : Type*} (U : Ultrafilter I) {t : I → P} {x : I → X}
    (ht : Tendsto t U (𝓝 p)) (hx : ∀ᶠ i in (U : Filter I), x i ∈ k (t i)) :
    ∃ y ∈ k p, ∃ g : I → G, Tendsto (fun i => a.act (g i) (x i)) U (𝓝 y) := by
  obtain ⟨_, ⟨y, hy, rfl⟩, hl⟩ := h.exists_tendsto U (x := fun i => a.orbitProjection (x i)) ht
    (hx.mono fun _ hi => mem_image_of_mem _ hi)
  exact ⟨y, hy, a.tendsto_q_iff.mp hl⟩

theorem upperCompact_iff [FirstCountableTopology P] [TopologicalSpace.MetrizableSpace a.OrbitSpace] :
    UpperCompact (fun t => a.orbitProjection '' k t) p ↔
      ∀ (U : Ultrafilter ℕ) (t : ℕ → P) (x : ℕ → X), Tendsto t U (𝓝 p) →
        (∀ᶠ n in (U : Filter ℕ), x n ∈ k (t n)) →
          ∃ y ∈ k p, ∃ g : ℕ → G, Tendsto (fun n => a.act (g n) (x n)) U (𝓝 y) := by
  refine ⟨fun h U _ _ => a.exists_tendsto_act h U, fun h => ?_⟩
  rw [upperCompact_iff_ultraSeq]
  intro U t z ht hz
  simp only [mem_image] at hz
  obtain ⟨x, hx⟩ := Filter.skolem.mp hz
  obtain ⟨y, hy, hl⟩ := h U t x ht (hx.mono fun _ h => h.1)
  exact ⟨a.orbitProjection y, mem_image_of_mem _ hy,
    (a.tendsto_q_iff.mpr hl).congr' (hx.mono fun _ h => h.2)⟩

end Yamabe.Gauge.AffineAction

end

end OAI
