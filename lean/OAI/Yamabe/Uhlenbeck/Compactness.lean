module

public import OAI.Yamabe.Uhlenbeck.ConcentrationThreshold
public import OAI.Yamabe.Uhlenbeck.LimitFrames
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.HalfSpace
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.Isometries
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Bundle.SpinorNorm
import OAI.Yamabe.Uhlenbeck.Augmented
import OAI.Yamabe.Uhlenbeck.Extension
import OAI.Yamabe.Uhlenbeck.DiscreteSingularities
import OAI.Yamabe.Uhlenbeck.GaugeStabilization
import OAI.Yamabe.Uhlenbeck.LocalCompactness
import OAI.Yamabe.Uhlenbeck.LimitTransport

namespace OAI

/-!
# Global compactness

This handles both augmented equations with possible concentration and
ordinary equations with small energy. The former is the general case;
use zero auxiliary fields to deduce the latter. The small energy condition
then excludes concentration.
-/

noncomputable section

namespace Yamabe.Uhlenbeck.Compactness

open GlobalLimit Manifolds Monopole Set Filter Topology MeasureTheory
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

/-! ## Elementary concentration-compactness lemmas -/

section

variable {X I : Type*} [TopologicalSpace X] {s : Set X}

/-- For a bounded additive compact-set energy, at most finitely many points
have concentration mass at least ε. Bounds and additivity need hold only
eventually (for each compact test). -/
private theorem finite_concentration [LocallyCompactSpace X] [T2Space X] (hs : IsOpen s)
    {l : Filter I} [l.NeBot] {e : I → Set X → ℝ} {M ε : ℝ}
    (hε : 0 < ε)
    (hbound : ∀ K, IsCompact K → K ⊆ s → ∀ᶠ i in l, e i K ≤ M)
    (hadd : ∀ ⦃K L⦄, IsCompact K → IsCompact L → K ⊆ s → L ⊆ s → Disjoint K L →
      ∀ᶠ i in l, e i (K ∪ L) = e i K + e i L)
    {S : Set X} (hS : S ⊆ s)
    (hmass : ∀ x ∈ S, ∀ K, IsCompact K → K ⊆ s → K ∈ 𝓝 x → ∀ᶠ i in l, ε ≤ e i K) :
    S.Finite := by
  classical
  have lower (F : Finset X) {t : Set X} (hF : ↑F ⊆ S ∩ t) (ht : IsOpen t) (hts : t ⊆ s) :
      ∃ K, IsCompact K ∧ K ⊆ t ∧ ∀ᶠ i in l, F.card * ε ≤ e i K := by
    induction F using Finset.induction_on generalizing t with
    | empty =>
      refine ⟨∅, isCompact_empty, empty_subset _, ?_⟩
      filter_upwards [hadd isCompact_empty isCompact_empty
        (empty_subset _) (empty_subset _) (by simp)] with i hi
      simp at hi
      simp [hi]
    | insert x F hxF ih =>
      rw [Finset.coe_insert, insert_subset_iff] at hF
      obtain ⟨K, hKc, hxK, hK⟩ := exists_compact_subset (ht.sdiff F.isClosed) ⟨hF.1.2, hxF⟩
      have hKt := hK.trans sdiff_subset
      obtain ⟨L, hLc, hL, hlow⟩ := ih
        (fun y hy => show y ∈ S ∩ (t \ K) from ⟨(hF.2 hy).1, (hF.2 hy).2, fun hh => (hK hh).2 hy⟩)
        (ht.sdiff hKc.isClosed) (sdiff_subset.trans hts)
      have hLt := hL.trans sdiff_subset
      refine ⟨L ∪ K, hLc.union hKc, union_subset hLt hKt, ?_⟩
      filter_upwards [hlow, hmass x hF.1.1 K hKc (hKt.trans hts) (mem_interior_iff_mem_nhds.mp hxK),
        hadd hLc hKc (hLt.trans hts) (hKt.trans hts) (disjoint_left.mpr fun _ h => (hL h).2)]
        with i h₁ h₂ h₃
      rw [Finset.card_insert_of_notMem hxF, Nat.cast_add, Nat.cast_one, add_mul, one_mul, h₃]
      exact add_le_add h₁ h₂
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt (M / ε)
  obtain ⟨F, hF, rfl⟩ := Set.Infinite.exists_subset_card_eq h n
  obtain ⟨K, hKc, hKs, hl⟩ := lower F (subset_inter hF (hF.trans hS)) hs (Subset.refl _)
  obtain ⟨_, a, b⟩ := (hl.and (hbound K hKc hKs)).exists
  exact ((div_lt_iff₀ hε).mp hn).not_ge (a.trans b)

/-- For one bounded additive compact-set energy, there is no concentration
at any point outside s, testing only compact subsets of s. -/
private theorem exists_nhd_small [T2Space X]
    {e : Set X → ℝ} {M ε : ℝ}
    (hε : 0 < ε)
    (hbound : ∀ K, IsCompact K → K ⊆ s → e K ≤ M)
    (hadd : ∀ ⦃K L⦄, IsCompact K → IsCompact L → K ⊆ s → L ⊆ s → Disjoint K L →
      e (K ∪ L) = e K + e L)
    {x : X} (hx : x ∉ s) :
    ∃ t, IsOpen t ∧ x ∈ t ∧ ∀ K, IsCompact K → K ⊆ s ∩ t → e K < ε := by
  let S := e '' {K | IsCompact K ∧ K ⊆ s}
  have hn : S.Nonempty := ⟨_, ∅, ⟨isCompact_empty, empty_subset s⟩, rfl⟩
  have hb : BddAbove S := by
    use M
    rintro _ ⟨L, ⟨hl, hs⟩, rfl⟩
    exact hbound L hl hs
  obtain ⟨_, ⟨L, ⟨hLc, hLs⟩, rfl⟩, hlo⟩ := exists_lt_of_lt_csSup hn (sub_lt_self _ hε)
  refine ⟨_, hLc.isClosed.isOpen_compl, fun h => hx (hLs h), fun K hKc hK => ?_⟩
  have hKs := hK.trans inter_subset_left
  have hup : e (L ∪ K) ≤ sSup S :=
    le_csSup hb ⟨_, ⟨hLc.union hKc, union_subset hLs hKs⟩, rfl⟩
  rw [hadd hLc hKc hLs hKs (disjoint_right.mpr fun _ h => (hK h).2)] at hup
  exact lt_of_add_lt_add_left (hup.trans_lt (sub_lt_iff_lt_add.mp hlo))

end

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]
variable {ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)} {C : ℝ}

/-- The local estimates give a positive concentration threshold. -/
public theorem ε_pos (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)) : 0 < ε ρ :=
  (LocalCompactness.estimates ρ).pos

/-!
## From local compactness to global compactness

First locate the finite concentration set and extend the cloud bundle
on its complement. Pass the energy bound to the limit via compact-set
energies. This allows a second application of the local estimates, at the
now isolated punctures of the limit configuration. The resulting completed
configuration can be inserted as the limit slice of the cloud, since
away from the punctures the completion did not change any data.
-/

venues X E
variable {M : ℝ}

namespace GlobalLimit.EquationSolution

/-- Complete a solution through finitely many punctures. -/
private theorem BoundedSolutionOn.remove
    {d : EquationSolution X W} {s S : Set X}
    (hd : d.BoundedSolutionOn ρ C s (s \ S))
    (orth : ∀ k w, ‖ρ k w‖ = ‖w‖)
    (hf : ∀ x ∈ s, Inside x)
    (hS : S.Finite)
    (henergy : ∀ K, IsCompact K → K ⊆ s \ S → d.en K ≤ M) :
    ∃ (B : Bundle X SpinGaugeGroup) (z : Configuration X) (y : X → W),
      B.rotationBundle = d.B.rotationBundle ∧ d.q.Solves B ρ z y s ∧
      ∀ x ∉ s ∩ S, B.frame x = d.B.frame x ∧ z x = d.z x ∧ y x = d.y x := by
  have punct (x) (hx : x ∈ s) : s \ S ∈ 𝓝[≠] x := by
    have h : (S \ {x})ᶜ ∈ 𝓝 x :=
      (hS.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hd.so.mem_nhds hx),
      mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with y hy hS' hyx
    exact ⟨hy, fun hyS => hS' ⟨hyS, hyx⟩⟩
  have hdense : s ⊆ closure (s \ S) := by
    intro x hx
    have := hd.nhdsWithin_neBot hx (hf x hx)
    exact mem_closure_of_tendsto (show Tendsto id (𝓝[≠] x) _ from nhdsWithin_le_nhds)
      (punct x hx)

  refine extend_punct hd.so hS hdense hd.rot hd.coeff rfl hd.sol ?_
  intro x hx
  have hnot : x ∉ s \ S := fun h => h.2 hx.2
  obtain ⟨N, hN, hxN, hsmall⟩ :=
    exists_nhd_small (ε_pos ρ) henergy (fun {_ _} => hd.en_add) hnot
  exact hd.lim_puncture orth hx.1 (hf x hx.1) hnot (punct x hx.1)
    (hN.mem_nhds hxN) (fun K hK hs => (hsmall K hK hs).le)

variable {I : Type} {U : Ultrafilter I} {s : Set (FilterLimit U.toFilter × X)}
variable {d : EquationSolution (FilterLimit U.toFilter × X) W}

private abbrev reset (d : EquationSolution (FilterLimit U.toFilter × X) W)
    (B : Bundle (FilterLimit U.toFilter × X) SpinGaugeGroup)
    (z : Configuration (FilterLimit U.toFilter × X)) (y : FilterLimit U.toFilter × X → W) :
    EquationSolution (FilterLimit U.toFilter × X) W :=
  ⟨d.q, B, z, y⟩

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [FiniteDimensional ℝ
    E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
/-- Recognize preservation of finite slices after an extension. -/
private theorem reset_slice_eq
    {B : Bundle (FilterLimit U.toFilter × X) SpinGaugeGroup} {z : Configuration (FilterLimit U.toFilter × X)}
    {y : FilterLimit U.toFilter × X → W}
    (h : ∀ p : FilterLimit U.toFilter × X, p.1 ≠ FilterLimit.limitPoint →
      B.frame p = d.B.frame p ∧ z p = d.z p ∧ y p = d.y p)
    (i : I) :
    (d.reset B z y).slice (FilterLimit.at i) = d.slice (FilterLimit.at i) := by
  unfold slice
  congr 1
  · apply Bundle.ext
    funext x b
    exact congrFun (h (FilterLimit.at i, x) (FilterLimit.at_ne_limitPoint i)).1 (FilterLimit.at i, b)
  · funext x
    exact (h (FilterLimit.at i, x) (FilterLimit.at_ne_limitPoint i)).2.1
  · funext x
    exact (h (FilterLimit.at i, x) (FilterLimit.at_ne_limitPoint i)).2.2

/-- Desired conclusion of the two extraction steps: the configurations
on the finite slices have a limit, also filled through the punctures. -/
private def HasLimit (d : EquationSolution (FilterLimit U.toFilter × X) W)
    (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)) (s : Set (FilterLimit U.toFilter × X)) (S : Set X) : Prop :=
  ∃ (B : Bundle (FilterLimit U.toFilter × X) SpinGaugeGroup) (z : Configuration (FilterLimit U.toFilter × X))
    (y : FilterLimit U.toFilter × X → W),
    B.rotationBundle = d.B.rotationBundle ∧
    (∀ i : I, (d.reset B z y).slice (FilterLimit.at i) = d.slice (FilterLimit.at i)) ∧
    d.q.Solves B ρ z y (s \ ({FilterLimit.limitPoint} ×ˢ S)) ∧
    (d.q.slice FilterLimit.limitPoint).Solves (B.pull (Prod.mk FilterLimit.limitPoint)) ρ
      (z ∘ Prod.mk FilterLimit.limitPoint) (y ∘ Prod.mk FilterLimit.limitPoint) (Prod.mk FilterLimit.limitPoint ⁻¹' s)

/-- After we have compactness on the complement of S, remove the punctures
of the limit and incorporate the extended limit as our new limit slice. -/
private theorem BoundedSolutionOn.finish
    {S : Set X}
    (hd : d.BoundedSolutionOn ρ C s (s \ ({FilterLimit.limitPoint} ×ˢ S)))
    (orth : ∀ k w, ‖ρ k w‖ = ‖w‖)
    (hf : ∀ x, (FilterLimit.limitPoint, x) ∈ s → Inside x)
    (hS : S.Finite)
    (he : ∀ K, IsCompact K → K ⊆ Prod.mk FilterLimit.limitPoint ⁻¹' s →
      ∀ᶠ i in (U : Filter I), (d.slice (FilterLimit.at i)).en K ≤ M) :
    d.HasLimit ρ s S := by
  have hlim := hd.slice FilterLimit.limitPoint
  have hdom :
      Prod.mk FilterLimit.limitPoint ⁻¹' (s \ ({FilterLimit.limitPoint} ×ˢ S)) = (Prod.mk FilterLimit.limitPoint ⁻¹' s) \ S := by
    ext; simp
  rw [hdom] at hlim

  have henergy : ∀ K, IsCompact K → K ⊆ (Prod.mk FilterLimit.limitPoint ⁻¹' s) \ S →
      (d.slice FilterLimit.limitPoint).en K ≤ M := by
    intro K hK hKu
    have hi := hd.en_tendsto hK (hdom.symm ▸ hKu)
    exact le_of_tendsto hi (he K hK (hKu.trans sdiff_subset))

  obtain ⟨B₀, z₀, y₀, hr₀, hs₀, ha⟩ := hlim.remove orth hf hS henergy

  obtain ⟨B, z, y, hr, hs, hb, hz, hy, hp⟩ :=
    repack hd.uo (hd.rot.mono hd.sub) (hd.coeff.mono hd.uo hd.sub) rfl hd.sol
      (B₀ := B₀) (z₀ := z₀) (y₀ := y₀) hr₀
      (fun x hx => ha x (fun h => hx.2 ⟨rfl, h.2⟩))
  refine ⟨B, z, y, hr, reset_slice_eq hp, hs, ?_⟩
  rw [hb, hz, hy]
  exact hs₀

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
/-- Bounds on gauge-invariant norms pass to a smooth limit. -/
private theorem BoundedSolutionOn.of_regularSlices
    (hs : IsOpen s)
    {u} (hu : IsOpen u) (hsub : u ⊆ s)
    (orth : ∀ k w, ‖ρ k w‖ = ‖w‖)
    (hP : d.B.rotationBundle.RegularOn ⊤ s)
    (hq : d.q.RegularBackgroundOn d.B.rotationBundle ρ s)
    (h : d.q.Solves d.B ρ d.z d.y u)
    (hb : ∀ p ∈ regularSlices u, ‖d.z.v p‖ ≤ C ∧ ‖d.y p‖ ≤ C) :
    d.BoundedSolutionOn ρ C s u := by
  have hv := h.conf.norm_v
  have hy := h.aux.continuous_norm (d.B.isometric_push orth)
  refine ⟨hs, hu, hsub, hP, hq, h, ?_, ?_⟩
  · intro p hp
    have : (𝓝[regularSlices u] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure_regularSlices hu hp)
    exact le_of_tendsto ((hv p hp).mono regularSlices_subset)
      (by filter_upwards [self_mem_nhdsWithin] with q hq; exact (hb q hq).1)
  · intro p hp
    have : (𝓝[regularSlices u] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure_regularSlices hu hp)
    exact le_of_tendsto ((hy p hp).mono regularSlices_subset)
      (by filter_upwards [self_mem_nhdsWithin] with q hq; exact (hb q hq).2)

/-- Extend over the regular part and then across the limit punctures. -/
private theorem BoundedSolutionOn.extract
    (hd : d.BoundedSolutionOn ρ C s (regularSlices s))
    (orth : ∀ k w, ‖ρ k w‖ = ‖w‖)
    (hf : ∀ x, (FilterLimit.limitPoint, x) ∈ s → Inside x)
    (he : ∀ K, IsCompact K → K ⊆ Prod.mk FilterLimit.limitPoint ⁻¹' s →
      ∀ᶠ i in (U : Filter I), (d.slice (FilterLimit.at i)).en K ≤ M)
    {S : Set X} (hS : S.Finite)
    (hframe : ∀ x ∈ (Prod.mk FilterLimit.limitPoint ⁻¹' s) \ S, d.lim ρ (regularSlices s) (FilterLimit.limitPoint, x)) :
    d.HasLimit ρ s S := by
  let u := s \ ({FilterLimit.limitPoint} ×ˢ S)
  have hus : u ⊆ s := sdiff_subset
  have hlu : regularSlices u = regularSlices s := by
    ext p
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hm => h.2 hm.1⟩, h.2⟩⟩
  have hmiss : IsClosed ({FilterLimit.limitPoint} : Set (FilterLimit U.toFilter)) :=
    ⟨FilterLimit.isOpen_iff.mpr fun h => (h rfl).elim⟩
  have hu : IsOpen u := hd.so.sdiff (hmiss.prod hS.isClosed)

  have hf' : ∀ x, (FilterLimit.limitPoint, x) ∈ u → BoundaryChartAt ⊤ x := fun x hx => (hf x hx.1).halfAt
  obtain ⟨B, z, y, hr, hsol, hp⟩ :=
    extend_cloud_aug hu hf' (hd.rot.mono hus) (hd.coeff.mono hu hus) rfl (hlu ▸ hd.sol) (by
      rw [hlu]
      exact fun x hx => hframe x ⟨hx.1, fun h => hx.2 ⟨rfl, h⟩⟩)
  have hd' : (d.reset B z y).BoundedSolutionOn ρ C s u := by
    apply BoundedSolutionOn.of_regularSlices hd.so hu hus orth (hr ▸ hd.rot) (hr ▸ hd.coeff) hsol
    rw [hlu]
    intro p h
    obtain ⟨-, hz, hy⟩ := hp p h.2
    change ‖(z p).2‖ ≤ _ ∧ ‖y p‖ ≤ _
    rw [hz, hy]
    exact ⟨hd.zv _ h, hd.yv _ h⟩

  have he' : ∀ K, IsCompact K → K ⊆ Prod.mk FilterLimit.limitPoint ⁻¹' s →
      ∀ᶠ i in (U : Filter I), ((d.reset B z y).slice (FilterLimit.at i)).en K ≤ M := by
    simp_rw [reset_slice_eq hp]
    exact he
  obtain ⟨B', z', y', hr', hp', hsol', hlim'⟩ := hd'.finish orth hf hS he'
  exact ⟨B', z', y', hr'.trans hr, fun i => (hp' i).trans (reset_slice_eq hp i),
    hsol', hlim'⟩

/-- Locate concentration. The ultrafilter dichotomy gives small
energy eventually on a compact neighborhood of each remaining point. -/
private theorem BoundedSolutionOn.locate
    (hd : d.BoundedSolutionOn ρ C s (regularSlices s))
    (orth : ∀ k w, ‖ρ k w‖ = ‖w‖)
    (hf : ∀ x, (FilterLimit.limitPoint, x) ∈ s → Inside x)
    (he : ∀ K, IsCompact K → K ⊆ Prod.mk FilterLimit.limitPoint ⁻¹' s →
      ∀ᶠ i in (U : Filter I), (d.slice (FilterLimit.at i)).en K ≤ M) :
    ∃ S : Set X, S.Finite ∧ S ⊆ Prod.mk FilterLimit.limitPoint ⁻¹' s ∧
      (∀ x ∈ S, ∀ K, IsCompact K → K ⊆ Prod.mk FilterLimit.limitPoint ⁻¹' s → K ∈ 𝓝 x →
        ∀ᶠ i in (U : Filter I), ε ρ ≤ (d.slice (FilterLimit.at i)).en K) ∧
      ∀ x ∈ (Prod.mk FilterLimit.limitPoint ⁻¹' s) \ S, d.lim ρ (regularSlices s) (FilterLimit.limitPoint, x) := by
  let Ω := Prod.mk FilterLimit.limitPoint ⁻¹' s
  have hΩ : IsOpen Ω := hd.so.preimage (by fun_prop)
  let S := {x ∈ Ω | ∀ K, IsCompact K → K ⊆ Ω → K ∈ 𝓝 x →
    ∀ᶠ i in (U : Filter I), ε ρ ≤ (d.slice (FilterLimit.at i)).en K}
  have hsub : S ⊆ Ω := fun _ h => h.1

  refine ⟨S, finite_concentration hΩ (ε_pos ρ) he ?_ hsub (fun _ hx => hx.2),
    hsub, fun _ hx => hx.2, ?_⟩
  · intro K L hK hL hKs hLs hdj
    filter_upwards [eventually_slice_subset hd.so hK hKs, eventually_slice_subset hd.so hL hLs]
      with i hKi hLi
    exact (hd.slice _).en_add hK hL hKi hLi hdj
  · intro x hx
    have : ¬ ∀ K, IsCompact K → K ⊆ Ω → K ∈ 𝓝 x →
        ∀ᶠ i in (U : Filter I), ε ρ ≤ (d.slice (FilterLimit.at i)).en K :=
      fun h => hx.2 ⟨hx.1, h⟩
    simp only [not_forall] at this
    obtain ⟨K, hK, hKs, hxK, hlow⟩ := this
    apply hd.lim_cloud orth hx.1 (hf _ hx.1) hK hKs hxK
    filter_upwards [U.eventually_not.mpr hlow] with i hi
    exact (not_le.mp hi).le

end GlobalLimit.EquationSolution

variable {I : Type} {U : Ultrafilter I} {s : Set (FilterLimit U.toFilter × X)}
  {P : Bundle (FilterLimit U.toFilter × X) SO4}

/-- Compactness modulo gauge for augmented solutions. The limiting solution
is smooth on the limit domain; the family bundle data certifies convergence
off finitely many points S there, each carrying concentration at least ε. -/
public theorem compact_aug
    (orth : ∀ k v, ‖ρ k v‖ = ‖v‖)
    (hs : IsOpen s)
    (hf : ∀ x, (FilterLimit.limitPoint, x) ∈ s → Inside x)
    (hP : P.RegularOn ⊤ s)
    {q : AugmentedEquation (FilterLimit U.toFilter × X) W}
    (hq : q.RegularBackgroundOn P ρ s)
    {B : I → Bundle X SpinGaugeGroup} {z : I → Configuration X} {y : I → X → W}
    (hr : ∀ i, (B i).rotationBundle = P.pull (Prod.mk (FilterLimit.at i)))
    (h : ∀ i, (q.slice (FilterLimit.at i)).Solves (B i) ρ (z i) (y i) (Prod.mk (FilterLimit.at i) ⁻¹' s))
    (hv : ∀ i x, (FilterLimit.at i, x) ∈ s → ‖(z i).v x‖ ≤ C)
    (hw : ∀ i x, (FilterLimit.at i, x) ∈ s → ‖y i x‖ ≤ C)
    (he : ∀ K, IsCompact K → K ⊆ Prod.mk FilterLimit.limitPoint ⁻¹' s →
      ∀ᶠ i in (U : Filter I), energy (q.slice (FilterLimit.at i)).toEquation (B i) (z i) K ≤ M) :
    ∃ (S : Set X)
      (B' : Bundle (FilterLimit U.toFilter × X) SpinGaugeGroup) (z' : Configuration (FilterLimit U.toFilter × X))
      (y' : FilterLimit U.toFilter × X → W),
      S.Finite ∧ S ⊆ Prod.mk FilterLimit.limitPoint ⁻¹' s ∧
      B'.rotationBundle = P ∧
      (∀ i, B'.pull (Prod.mk (FilterLimit.at i)) = B i ∧ z' ∘ Prod.mk (FilterLimit.at i) = z i ∧
        y' ∘ Prod.mk (FilterLimit.at i) = y i) ∧
      q.Solves B' ρ z' y' (s \ ({FilterLimit.limitPoint} ×ˢ S)) ∧
      (q.slice FilterLimit.limitPoint).Solves (B'.pull (Prod.mk FilterLimit.limitPoint)) ρ
        (z' ∘ Prod.mk FilterLimit.limitPoint) (y' ∘ Prod.mk FilterLimit.limitPoint) (Prod.mk FilterLimit.limitPoint ⁻¹' s) ∧
      ∀ x ∈ S, ∀ K, IsCompact K → K ⊆ Prod.mk FilterLimit.limitPoint ⁻¹' s → K ∈ 𝓝 x →
        ∀ᶠ i in (U : Filter I), ε ρ ≤ energy (q.slice (FilterLimit.at i)).toEquation (B i) (z i) K := by
  obtain ⟨b, z₁, y₁, hr₁, hsol, hpack⟩ := pack hs hP hq hr h
  let d : EquationSolution (FilterLimit U.toFilter × X) W := ⟨q, b, z₁, y₁⟩
  have hsl (i : I) : d.slice (FilterLimit.at i) = ⟨q.slice (FilterLimit.at i), B i, z i, y i⟩ := by
    unfold EquationSolution.slice
    obtain ⟨hb, hz, hy⟩ := hpack i
    dsimp only [d]
    rw [hb, hz, hy]

  have hd : d.BoundedSolutionOn ρ C s (regularSlices s) := by
    refine ⟨hs, regularSlices_open hs, regularSlices_subset, hr₁ ▸ hP, hr₁ ▸ hq, hsol, ?_, ?_⟩
    · rintro ⟨_ | i, x⟩ hx
      · exact (hx.2 rfl).elim
      · have := hv i x hx.1
        rw [← (hpack i).2.1] at this
        exact this
    · rintro ⟨_ | i, x⟩ hx
      · exact (hx.2 rfl).elim
      · have := hw i x hx.1
        rw [← (hpack i).2.2] at this
        exact this
  have he' : ∀ K, IsCompact K → K ⊆ Prod.mk FilterLimit.limitPoint ⁻¹' s →
      ∀ᶠ i in (U : Filter I), (d.slice (FilterLimit.at i)).en K ≤ M := by
    simp_rw [hsl]
    exact he

  obtain ⟨S, hS, hSsub, hmass, hframe⟩ := hd.locate orth hf he'
  obtain ⟨B', z', y', hr', hsl', hsol', hlim⟩ := hd.extract orth hf he' hS hframe

  refine ⟨S, B', z', y', hS, hSsub, hr'.trans hr₁, fun i => ?_, hsol', hlim, ?_⟩
  · have hsli := (hsl' i).trans (hsl i)
    exact ⟨congrArg EquationSolution.B hsli, congrArg EquationSolution.z hsli, congrArg EquationSolution.y hsli⟩
  · simp_rw [hsl] at hmass
    exact hmass

/-!
## Non-augmented consequences

View ordinary solution data as augmented data by setting all auxiliary
terms to zero. The threshold here just uses auxiliary representation
the trivial one on ℝ.
-/

local notation "τ" => SmoothGroupHom.trivialGL SpinGaugeGroup ℝ

private theorem τ_orth : ∀ k v, ‖τ k v‖ = ‖v‖ := fun _ _ => rfl

public theorem threshold_pos : 0 < threshold := ε_pos τ

/-- Local form: produce a limiting frame at an interior point where
energy concentration is excluded. The frame criterion is designed for use
in `extend_cloud`, e.g., when boundary frames have been supplied separately. -/
public theorem localFrame
    (hs : IsOpen s)
    {x : X} (hx : (FilterLimit.limitPoint, x) ∈ s)
    (hf : Inside x)
    (hP : P.RegularOn ⊤ s)
    {q : Equation (FilterLimit U.toFilter × X)}
    (hq : q.RegularBackgroundOn P s)
    {B : Bundle (FilterLimit U.toFilter × X) SpinGaugeGroup} {z : Configuration (FilterLimit U.toFilter × X)}
    (hr : B.rotationBundle = P)
    (hB : B.RegularOn ⊤ (regularSlices s))
    (hz : B.SmoothConfigOn ⊤ z (regularSlices s))
    (h : EqOn (q.operator B z) 0 (regularSlices s))
    (hv : ∀ p ∈ regularSlices s, ‖z.v p‖ ≤ C)
    (he : ∀ K, IsCompact K → K ⊆ Prod.mk FilterLimit.limitPoint ⁻¹' s →
      ∀ᶠ i in (U : Filter I), energy (q.slice (FilterLimit.at i))
        (B.pull (Prod.mk (FilterLimit.at i))) (z ∘ Prod.mk (FilterLimit.at i)) K ≤ threshold) :
    LimitFrame B z (regularSlices s) (FilterLimit.limitPoint, x) := by
  subst P
  let d : EquationSolution (FilterLimit U.toFilter × X) ℝ := ⟨AugmentedEquation.plain q, B, z, 0⟩
  have hd : d.BoundedSolutionOn τ (max C 0) s (regularSlices s) := by
    have hq' := AugmentedEquation.goodOn_plain hs hP hq
    refine ⟨hs, regularSlices_open hs, regularSlices_subset, hP, hq', ?_, ?_, ?_⟩
    · exact AugmentedEquation.solves_plain (regularSlices_open hs) hB
        (hq'.mono (regularSlices_open hs) regularSlices_subset).equation hz (fun _ hp => h hp)
    · exact fun p hp => (hv p hp).trans (le_max_left _ _)
    · intro p _
      change ‖(0 : ℝ)‖ ≤ _
      rw [norm_zero]
      exact le_max_right _ _
  obtain ⟨N, hNc, hxN, hNs⟩ := exists_compact_subset (hs.preimage (by fun_prop))
    (show x ∈ Prod.mk FilterLimit.limitPoint ⁻¹' s from hx)
  obtain ⟨k, z', y', hz', -, hevent⟩ :=
    hd.lim_cloud τ_orth hx hf hNc hNs (mem_interior_iff_mem_nhds.mp hxN) (he N hNc hNs)
  exact ⟨k, z', hz', hevent.mono fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩⟩

/-- Gauge compactness, small energy case with no auxiliary fields. -/
public theorem compact
    (hs : IsOpen s)
    (hf : ∀ x, (FilterLimit.limitPoint, x) ∈ s → Inside x)
    (hP : P.RegularOn ⊤ s)
    {q : Equation (FilterLimit U.toFilter × X)}
    (hq : q.RegularBackgroundOn P s)
    {B : I → Bundle X SpinGaugeGroup} {z : I → Configuration X}
    (hr : ∀ i, (B i).rotationBundle = P.pull (Prod.mk (FilterLimit.at i)))
    (hB : ∀ i, (B i).RegularOn ⊤ (Prod.mk (FilterLimit.at i) ⁻¹' s))
    (hz : ∀ i, (B i).SmoothConfigOn ⊤ (z i) (Prod.mk (FilterLimit.at i) ⁻¹' s))
    (h : ∀ i, EqOn ((q.slice (FilterLimit.at i)).operator (B i) (z i)) 0 (Prod.mk (FilterLimit.at i) ⁻¹' s))
    (hv : ∀ i x, (FilterLimit.at i, x) ∈ s → ‖(z i).v x‖ ≤ C)
    (hlt : M < threshold)
    (he : ∀ K, IsCompact K → K ⊆ Prod.mk FilterLimit.limitPoint ⁻¹' s →
      ∀ᶠ i in (U : Filter I), energy (q.slice (FilterLimit.at i)) (B i) (z i) K ≤ M) :
    ∃ (B' : Bundle (FilterLimit U.toFilter × X) SpinGaugeGroup) (z' : Configuration (FilterLimit U.toFilter × X)),
      B'.rotationBundle = P ∧
      (∀ i, B'.pull (Prod.mk (FilterLimit.at i)) = B i ∧ z' ∘ Prod.mk (FilterLimit.at i) = z i) ∧
      B'.RegularOn ⊤ s ∧ B'.SmoothConfigOn ⊤ z' s ∧ EqOn (q.operator B' z') 0 s := by
  have hq' := AugmentedEquation.goodOn_plain hs hP hq
  have hi (i : I) : ((AugmentedEquation.plain q).slice (FilterLimit.at i)).Solves
      (B i) τ (z i) 0 (Prod.mk (FilterLimit.at i) ⁻¹' s) := by
    have hqi := (hq'.slice hs hP (FilterLimit.at i)).equation
    rw [← hr i] at hqi
    exact AugmentedEquation.solves_plain (q := q.slice (FilterLimit.at i)) (hs.preimage (by fun_prop))
      (hB i) hqi (hz i) (fun _ hp => h i hp)
  obtain ⟨S, B', z', y', -, hsub, hr', hp, hsol, -, hmass⟩ :=
    compact_aug (C := max C 0) (M := M) (z := z) (y := fun _ => 0)
      τ_orth hs hf hP hq' hr hi (fun i x hx => (hv i x hx).trans (le_max_left _ _))
      (by simp) he

  have hS : S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hxS
    obtain ⟨K, hK, hxK, hKs⟩ := exists_compact_subset (hs.preimage (by fun_prop)) (hsub hxS)
    obtain ⟨_, hlo, hup⟩ := ((hmass x hxS K hK hKs (mem_interior_iff_mem_nhds.mp hxK)).and
      (he K hK hKs)).exists
    exact hlt.not_ge (hlo.trans hup)
  rw [hS, prod_empty, sdiff_empty] at hsol
  exact ⟨B', z', hr', fun i => ⟨(hp i).1, (hp i).2.1⟩,
    hsol.b, hsol.conf, fun x hx => hsol.zero_plain x hx⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- For closed X and a solution family already extended through the limit
on a parameter neighborhood, pass to actual gauges in the fixed combined
bundle. -/
private theorem fixed_gauges [CompactSpace X] {B : Bundle X SpinGaugeGroup}
    (hB : B.Regular ⊤)
    {q : Equation (FilterLimit U.toFilter × X)}
    (hq : q.RegularBackground (B.rotationBundle.pull Prod.snd))
    {z : I → Configuration X} {T : Set (FilterLimit U.toFilter)} (hT : IsOpen T) (ha : FilterLimit.limitPoint ∈ T)
    {B' : Bundle (FilterLimit U.toFilter × X) SpinGaugeGroup} {z₁ : Configuration (FilterLimit U.toFilter × X)}
    (hr : B'.rotationBundle = B.rotationBundle.pull Prod.snd)
    (hp : ∀ i, B'.pull (Prod.mk (FilterLimit.at i)) = B ∧ z₁ ∘ Prod.mk (FilterLimit.at i) = z i)
    (hb : B'.RegularOn ⊤ (T ×ˢ univ))
    (hz : B'.SmoothConfigOn ⊤ z₁ (T ×ˢ univ))
    (hop : EqOn (q.operator B' z₁) 0 (T ×ˢ univ)) :
    ∃ (z' : Configuration (FilterLimit U.toFilter × X)),
      (B.pull Prod.snd).SmoothConfig ⊤ z' ∧
      (q.slice FilterLimit.limitPoint).operator B (z' ∘ Prod.mk FilterLimit.limitPoint) = 0 ∧
      ∀ᶠ i in (U : Filter I), ∃ u, B.SmoothBundleMap B ⊤ u ∧ (∀ x, SpinGaugeGroup.rot (u x) = 1) ∧
        z' ∘ Prod.mk (FilterLimit.at i) = B.act B u (z i) := by
  classical
  let B₀ := B'.pull (Prod.mk FilterLimit.limitPoint)
  have hs := hT.prod (isOpen_univ (X := X))
  have hB' (x : X) (_ : x ∈ (univ : Set X)) : B'.RegularAt ⊤ (FilterLimit.limitPoint, x) :=
    hb.regularAt (hs.mem_nhds ⟨ha, trivial⟩)
  have hz' (x : X) (_ : x ∈ (univ : Set X)) : B'.SmoothConfigAt ⊤ z₁ (FilterLimit.limitPoint, x) :=
    hz.smoothConfigAt (hs.mem_nhds ⟨ha, trivial⟩)
  have hb₀ (x : X) (hx : x ∈ (univ : Set X)) : B₀.RegularAt ⊤ x :=
    (hB' x hx).pull (smoothAt_const.prodMk smoothAt_id)
  have hr₀ : B₀.rotationBundle = B.rotationBundle :=
    congrArg (·.pull (Prod.mk FilterLimit.limitPoint)) hr

  -- There is a gauge from B₀ to B: realize it through one finite layer.
  obtain ⟨u, hu, hur⟩ : ∃ u, B₀.SmoothBundleMap B ⊤ u ∧ ∀ x, SpinGaugeGroup.rot (u x) = 1 := by
    obtain ⟨V, K, hV, haV, -, hK, v, -, hvr, hv, -⟩ :=
      stable_configuration isCompact_univ hB' hr hz' hb₀
        (fun _ _ => Bundle.smoothBundleMapAt_one) (fun _ => map_one _)
    rw [univ_subset_iff.mp hK] at hv
    obtain ⟨i, hi⟩ := (FilterLimit.tendsto_at.eventually
      (show ∀ᶠ p in 𝓝 FilterLimit.limitPoint, p ∈ V from hV.mem_nhds haV)).exists
    have hi' := (hv (FilterLimit.at i) hi).inv
    rw [(hp i).1] at hi'
    refine ⟨_, Bundle.smoothBundleMapOn_univ.mp hi', fun x => ?_⟩
    rw [map_inv, hvr, inv_one]

  -- Stabilize about that gauge.
  obtain ⟨V, K, hV, haV, -, hK, v, -, hvr, hv, hw⟩ :=
    stable_configuration isCompact_univ hB' hr hz'
      (fun x _ => hB x) (fun x _ => hu x) hur
  rw [univ_subset_iff.mp hK] at hv hw
  let w (p : FilterLimit U.toFilter) : Configuration X :=
    (B'.pull (Prod.mk p)).act B (v p) (z₁ ∘ Prod.mk p)
  change (B.pull Prod.snd).SmoothConfigOn ⊤ (fun p => w p.1 p.2) (V ×ˢ univ) at hw

  -- At the missing parameter the equation holds.
  have hsolve : ∃ y, (AugmentedEquation.plain (q.slice FilterLimit.limitPoint)).Solves
      B τ (w FilterLimit.limitPoint) y univ := by
    have hP : B'.rotationBundle.Regular ⊤ := by
      rw [hr]
      exact (hB.push SpinGaugeGroup.rot).pull smooth_snd
    rw [← hr] at hq
    have hq' := (AugmentedEquation.goodOn_plain isOpen_univ hP.regularOn hq).mono hs (subset_univ _)
    have hz₂ := (AugmentedEquation.solves_plain hs hb hq'.equation hz (fun _ hx => hop hx)).slice hs hq' FilterLimit.limitPoint
    have hq₂ := hq'.slice hs hP.regularOn FilterLimit.limitPoint
    have ha' : Prod.mk FilterLimit.limitPoint ⁻¹' (T ×ˢ (univ : Set X)) = univ :=
      eq_univ_of_forall fun _ => ⟨ha, trivial⟩
    rw [ha'] at hz₂ hq₂
    exact ⟨_, hz₂.act isOpen_univ hq₂ hB.regularOn hr₀.symm (hv _ haV) (hvr _)⟩
  obtain ⟨y, hsolve⟩ := hsolve

  -- Off V we need smoothness only: use the limit configuration there too.
  let z' : Configuration (FilterLimit U.toFilter × X) :=
    fun p => if p.1 ∈ V then w p.1 p.2 else w FilterLimit.limitPoint p.2
  have he (p : FilterLimit U.toFilter) (hp : p ∈ V) : z' ∘ Prod.mk p = w p :=
    funext fun _ => ite_eq_left hp

  refine ⟨z', ?_, ?_, ?_⟩
  · rintro ⟨p,x⟩
    by_cases hp' : p ∈ V
    · have hx := (hV.prod isOpen_univ).mem_nhds
        (show (p,x) ∈ V ×ˢ univ from ⟨hp', trivial⟩)
      exact (hw.smoothConfigAt hx).congr_of_eventuallyEq (mem_of_superset hx fun _ h => ite_eq_left h.1)
    · obtain _ | i := p
      · exact (hp' haV).elim
      apply xa_cloud
      rw [show z' ∘ Prod.mk (FilterLimit.at i) = w FilterLimit.limitPoint from funext fun _ => ite_eq_right hp']
      exact hsolve.conf x trivial
  · rw [he _ haV]
    exact funext fun x => hsolve.zero_plain x trivial
  · filter_upwards [FilterLimit.tendsto_at (hV.mem_nhds haV)] with i hi
    refine ⟨v (FilterLimit.at i), ?_, hvr _, ?_⟩
    · have h := Bundle.smoothBundleMapOn_univ.mp (hv (FilterLimit.at i) hi)
      rwa [(hp i).1] at h
    · rw [he _ hi]
      unfold w
      rw [(hp i).1, (hp i).2]

/-- Small energy gauge compactness for solutions in a fixed combined
bundle over a closed manifold. -/
public theorem compact_fixed [CompactSpace X] [Boundaryless X]
    {B : Bundle X SpinGaugeGroup}
    (hB : B.Regular ⊤)
    {q : Equation (FilterLimit U.toFilter × X)}
    (hq : q.RegularBackground (B.rotationBundle.pull Prod.snd))
    {z : I → Configuration X}
    (hlt : M < threshold)
    (h : ∀ᶠ i in (U : Filter I),
      B.SmoothConfig ⊤ (z i) ∧
      (q.slice (FilterLimit.at i)).operator B (z i) = 0 ∧
      (∀ x, ‖(z i).v x‖ ≤ C) ∧
      energy (q.slice (FilterLimit.at i)) B (z i) univ ≤ M) :
    ∃ (z' : Configuration (FilterLimit U.toFilter × X)),
      (B.pull Prod.snd).SmoothConfig ⊤ z' ∧
      (q.slice FilterLimit.limitPoint).operator B (z' ∘ Prod.mk FilterLimit.limitPoint) = 0 ∧
      ∀ᶠ i in (U : Filter I), ∃ u, B.SmoothBundleMap B ⊤ u ∧ (∀ x, SpinGaugeGroup.rot (u x) = 1) ∧
        z' ∘ Prod.mk (FilterLimit.at i) = B.act B u (z i) := by
  -- Work on the parameter open set of interest, since we do not have solution
  -- data at other parameters.
  let OK (i : I) := B.SmoothConfig ⊤ (z i) ∧
      (q.slice (FilterLimit.at i)).operator B (z i) = 0 ∧
      (∀ x, ‖(z i).v x‖ ≤ C)
  let T : Set (FilterLimit U.toFilter) := {p | FilterLimit.extend OK True p}
  have hT : IsOpen T := FilterLimit.isOpen_iff.mpr (fun _ =>
    h.mono fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1⟩)
  have ha : FilterLimit.limitPoint ∈ T := trivial
  have hs := hT.prod (isOpen_univ (X := X))

  have hP : (B.rotationBundle.pull (Prod.snd : FilterLimit U.toFilter × X → X)).Regular ⊤ :=
    (hB.push SpinGaugeGroup.rot).pull smooth_snd
  have hq' := AugmentedEquation.goodOn_plain isOpen_univ hP.regularOn hq
  have he (K) (_ : IsCompact K) (_ : K ⊆ Prod.mk FilterLimit.limitPoint ⁻¹' (T ×ˢ univ)) :
      ∀ᶠ i in (U : Filter I), energy (q.slice (FilterLimit.at i)) B (z i) K ≤ M := by
    filter_upwards [h] with i hi
    exact le_trans (energy_mono isOpen_univ hB.regularOn
      (hq'.slice isOpen_univ hP.regularOn (FilterLimit.at i)).equation (Bundle.smoothConfigOn_univ.mpr hi.1)
      isCompact_univ (Subset.refl _) (subset_univ _))
      hi.2.2.2

  obtain ⟨B', z₁, hr, hp, hb, hz, hop⟩ :=
    compact (C := C) (B := fun _ => B) (z := z)
      hs (fun x _ => Boundaryless.inside x) hP.regularOn (hq'.mono hs (subset_univ _)).equation
      (fun _ => rfl) (fun _ => hB.regularOn)
      (by
        intro i x hx
        have hi : OK i := hx.1
        have huniv : Prod.mk (FilterLimit.at i) ⁻¹' (T ×ˢ (univ : Set X)) = univ :=
          eq_univ_of_forall (fun _ => ⟨hx.1, trivial⟩)
        rw [huniv]
        exact hi.1 x)
      (fun i x hx => congrFun (show OK i from hx.1).2.1 x)
      (fun i x hx => (show OK i from hx.1).2.2 x)
      hlt he
  exact fixed_gauges hB hq hT ha hr hp hb hz hop

end Yamabe.Uhlenbeck.Compactness

end

end OAI
