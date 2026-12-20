module

public import OAI.NumberTheory.ShaAV.Bridge.Catalog
public import OAI.NumberTheory.ShaAV.MX.Theory
import OAI.NumberTheory.ShaAV.Bridge.Stage
import Mathlib.Analysis.Complex.IsIntegral
import OAI.NumberTheory.RankCircuits.Place.Weak

/-!
# Period exclusion

Adapted from `ShaFiniteness.Spec.Main`. This is the junction of point
approximation, transfer matrices, and arena impossibility.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits Filter

variable {X : AV} {F : Amb} {d : X.Defined F}

private def marking [TorusKit] {u : ParamV} (dim : u.dim = X.g) : Mark X u := by
  unfold Mark ParamV.Γ
  rw [dim]
  exact (X.torsionEquiv _ u.D_pos).symm

/-- Hardness of nonzero multiples, with allowance for the reduction in period. -/
def HardScaled (T : Twist (X.auto d)) (M : ℕ) : Prop :=
  ∀ a : ℤ, a ≠ 0 → (T.scale a).Hard (M / (a.natAbs : ℝ))

private lemma Timing.input {S u p M} (s : Timing S u p M) {T : Twist (X.auto d)}
    (hard : HardScaled T M) (k : T.Killed M) (i : Requests u) :
    Approx.Input S u p M (T.scale (scale i)) where
  clean := s.clean
  low := s.low
  high := s.high
  ple := s.ple
  logM := s.hi
  killed := k.scale _
  hard := by
    intro x Z h
    apply le_trans _ (hard _ (scale_bounds i).1 x Z h)
    have hm : 0 < M := p.property.pos.trans_le s.ple
    money only [s.lo, hm, scale_bounds i]

private lemma clean (X : AV) (F : Amb) [NumberField F] :
    ∀ᶠ q in cofinite, Good X F q := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have ne : ∀ᶠ q in cofinite, q ≠ p := by simp
  filter_upwards [ne, X.slack.cofinite, cofinite_unram F] with q h hs hu
  exact ⟨fun he => h (Subtype.ext he), hs, hu⟩

variable [TorusKit] [ArchTorusKit] [MetricKit]
  [Approximation] [MX.Theory] [ArenaTheory]
  [X.Standard] [X.Simple]

open IntermediateField in
lemma bounded [NumberField F] (d : X.Defined F) (facts : Facts X) :
    ∃ (L : Amb) (_ : NumberField L) (le : F ≤ L), ∀ᶠ M in atTop,
      ∀ T : Twist (X.auto (d.mono le)), T.Killed M → ¬HardScaled T M := by
  classical
  have : X.Algebraic := d.algebraic
  have pos : 0 < X.g := X.g_pos_iff.mpr AV.Simple.nontrivial
  have : NeZero X.g := ⟨pos.ne'⟩
  -- Enlarge the base field once and for all.
  obtain ⟨F₀, _, approx⟩ := Approximation.requests X
  have : NumberField ℚ⟮Complex.I⟯ :=
    numberField_adjoin (Set.finite_singleton _) (by
      rintro _ rfl; exact Complex.isIntegral_rat_I ℚ)
  let L := F ⊔ F₀ ⊔ ℚ⟮Complex.I⟯
  have imag : Complex.I ∈ L := adjoin_simple_le_iff.mp le_sup_right
  have le : F ≤ L := le_sup_left.trans le_sup_left
  refine ⟨L, inferInstance, le, ?_⟩
  have dl := d.mono le
  -- All thresholds independent of period.
  obtain ⟨S₀, ha⟩ := approx L (le_sup_right.trans le_sup_left) dl
  obtain ⟨S₁, hm⟩ := MX.Theory.kit X L dl
  obtain ⟨S₂, hg⟩ := out_finset (clean X L)
  obtain ⟨R, hn⟩ := ArenaTheory.limit
  let S := S₀ ∪ S₁ ∪ S₂
  have sub₀ : S₀ ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have sub₁ : S₁ ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have good : ∀ q ∉ S, Good X L q :=
    fun q h => hg q (fun hq => h (Finset.mem_union_right _ hq))
  have aux : ∀ᶠ u in largeV X.g,
      R ≤ u.L ∧ u.dim = X.g ∧ Module.finrank ℚ L ≤ u.Y ∧ Room S u :=
    (ParamV.tendsto_L.eventually (eventually_ge_atTop _)).and
      (ParamV.eventually_dim.and
        ((ParamV.tendsto_Y.eventually (eventually_ge_atTop _)).and (room S X.g)))
  filter_upwards [timing pos S ((ha S sub₀).and (hm.and aux))] with M h T k hard
  obtain ⟨u, ⟨request, kit, big, dim, many, hr⟩, p, s⟩ := h
  -- One catalog and arena: it has both the matrix kit and all switches.
  obtain ⟨C⟩ := catalog (marking dim) s k (good p s.clean).slack
    (fun i => request p M _ (s.input hard k i))
  obtain ⟨A, he, leL, cleanA, q, prepared⟩ := stage facts good imag dim many hr C
  have has := kit A he leL (fun q hq hq' => cleanA q hq (sub₁ hq'))
  exact hn A.u (he.symm ▸ big) A.K A.arena has q prepared

end SAV.Bridge
