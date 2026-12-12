module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Circuit
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.GradeBase
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Lift

/-!
# Flag, convexity, submean, and StateCosts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Filter Topology
open scoped OAI.Analysis.Harmonic unitInterval

open Expo TruncationCosts
open scoped Alphabet

namespace StateSpace

variable [Digit] [Full] [MeshCosts.DilationBounds.{1,1}] {A : Arena} [A.Spry] [A.FlagInterpolation] [A.Fold]
  {t : Therm} {ι : Type} [Finite ι]
variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S} {Ω : Expo p}
variable {ρ : deck p → Matrix ι ι ℤ}

lemma Hosts.gradePair {κ : Type} [Finite κ]
    {r} {f : T → StateSpace A t (ι ⊕ κ)}
    (hf : Hosts Ω r f) (he : ∀ γ, (r γ).toBlocks₁₂ = 0) :
    Hosts Ω (fun γ => (r γ).toBlocks₁₁) (fun x => (f x).gradeQ) ∧
    Hosts Ω (fun γ => (r γ).toBlocks₂₂) (fun x => (f x).gradeK) ∧
    total Ω (fun x => (f x).gradeQ) + total Ω (fun x => (f x).gradeK) ≤ total Ω f := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  let e (n : ℕ) : Labels ((Region.radius n).all (ι ⊕ κ)) ≃
      Labels ((Region.radius n).all ι) × Labels ((Region.radius n).all κ) :=
    (radial (ι := ι ⊕ κ) n).divide.toEquiv
  have m := CircuitInequalities.menu A Ω
  have table := hf.manifest
  obtain ⟨q,k⟩ := hf.mono.grade he
  have good n : GoodChart (e n) := GoodChart.of_addEquiv _
  have gate n := m.gradeFlag (good n) (table.entry n).hosts (table.entry n).capped
    (τ := q.labels (.radius n)) (μ := k.labels (.radius n)) (fun γ => by
      classical
      rw [table.mono.labels_aut,q.labels_aut,k.labels_aut]
      exact (Region.radius n).triangular_divide _ (he γ))
  have mQ : Manifest Ω (fun γ => (r γ).toBlocks₁₁)
      (fun n x => Arena.gradeQ (e n) (radialRows f n x)) (fun x => (f x).gradeQ) := by
    refine ⟨q, fun n => ⟨(gate n).1, fun x =>
      ((table.entry n).capped x).imp fun _ h => h.gradeQ (good n)⟩,
      table.span.imp (fun _ h n => (h n).post (Arena.short_gradeQ _)), fun x => ?_⟩
    rw [val_gradeQ]
    exact ((AmbientSpace.lipschitz_gradeQ.continuous.tendsto _).comp (table.tends x)).congr
      (fun _ => AmbientSpace.gradeQ_embed ..)
  have mK : Manifest Ω (fun γ => (r γ).toBlocks₂₂)
      (fun n x => Arena.gradeK (e n) (radialRows f n x)) (fun x => (f x).gradeK) := by
    refine ⟨k, fun n => ⟨(gate n).2.1, fun x =>
      ((table.entry n).capped x).imp fun _ h => h.gradeK (good n)⟩,
      table.span.imp (fun _ h n => (h n).post (Arena.short_gradeK _)), fun x => ?_⟩
    rw [val_gradeK]
    exact ((AmbientSpace.lipschitz_gradeK.continuous.tendsto _).comp (table.tends x)).congr
      (fun _ => AmbientSpace.gradeK_embed ..)
  exact ⟨mQ.hosts,mK.hosts,
    mQ.hosts.quote.add_le mK.hosts.quote mQ mK hf.quote fun n => (gate n).2.2⟩

section
variable {X : Type} [Alphabet X] {r : deck p →* Equiv.Perm X}

omit [Full] [MeshCosts.DilationBounds.{1,1}] [A.FlagInterpolation] [A.Fold] [A.Spry] [Alphabet X] in
private lemma of_tame {u : T → A X} (h : Ω.Tame (A.monodromy r) u) :
    A.Hosts Ω r u := ⟨fun γ x => (h.eqv γ x).trans (A.mono_apply ..), h.span⟩

omit [MeshCosts.DilationBounds.{1,1}] [A.FlagInterpolation] [A.Fold] in
private lemma finiteConvex {f g : T → A X}
    (hf : A.Hosts Ω r f) (hg : A.Hosts Ω r g) (s : I) :
    A.Hosts Ω r (fun x => chord (f x) (g x) s) ∧
    A.total Ω (fun x => chord (f x) (g x) s) ≤
      (1 - (s : ℝ)) * A.total Ω f + (s : ℝ) * A.total Ω g := by
  obtain ⟨a,b⟩ := (FinitePricing.schedule Ω _).convex hf.tame hg.tame s
  rw [(of_tame a).cash,hf.cash,hg.cash]
  exact ⟨of_tame a,b⟩

open MeasureTheory

omit [MeshCosts.DilationBounds.{1,1}] [A.FlagInterpolation] [A.Fold] in
private lemma finiteCenter {u : T → C(Circle, A X)}
    (hu : ∀ z, A.Hosts Ω r (fun x => u x z))
    (hs : ∃ d, ∀ z, Ω.Span d (fun x => u x z)) :
    A.Hosts Ω r (fun x => wCenter (u x)) ∧
    Integrable (fun z => A.total Ω (fun x => u x z)) OAI.Analysis.Harmonic.circleMeasure ∧
    A.total Ω (fun x => wCenter (u x)) ≤
      ∫ z, A.total Ω (fun x => u x z) ∂OAI.Analysis.Harmonic.circleMeasure := by
  obtain ⟨a,_,b,c⟩ := (FinitePricing.schedule Ω _).center (fun z => (hu z).tame) hs
  simp_rw [(of_tame a).cash, (hu _).cash]
  exact ⟨of_tame a,b,c⟩
end

lemma Hosts.convexPair {f g : T → StateSpace A t ι} (hf : Hosts Ω ρ f) (hg : Hosts Ω ρ g) (s : I) :
    Hosts Ω ρ (fun x => chord (f x) (g x) s) ∧
    total Ω (fun x => chord (f x) (g x) s) ≤
      (1 - (s : ℝ)) * total Ω f + (s : ℝ) * total Ω g := by
  let u : Rolls A ι T := fun n x => chord ((f x).rho n) ((g x).rho n) s
  have h (n : ℕ) := finiteConvex (hf.board (.radius n)) (hg.board (.radius n)) s
  have m : Manifest Ω ρ u (fun x => chord (f x) (g x) s) := by
    refine ⟨hf.mono, fun n => ⟨(h n).1, fun x => ⟨t,Arena.Caps.chord
      (caps_restrict _ (f x)) (caps_restrict _ (g x)) s⟩⟩, ?_, fun x => ?_⟩
    · obtain ⟨d,hd⟩ := hf.manifest.span
      obtain ⟨e,he⟩ := hg.manifest.span
      obtain ⟨b,db,eb⟩ := Ω.common d e
      exact ⟨b, fun n => ((hd n).mono db).chord ((he n).mono eb) s⟩
    · rw [isometry_val.map_chord]
      exact (((short_chord s).continuous.tendsto _).comp
        ((tendsto_rho (f x)).prodMk_nhds (tendsto_rho (g x)))).congr
          (fun _ => ((AmbientSpace.isometry_embed _).map_chord ..).symm)
  exact ⟨m.hosts,m.hosts.quote.le m
    ((hf.quote.const_mul _).add (hg.quote.const_mul _)) (fun n => (h n).2)⟩

-- Compare PeriodBounds.StateSpace.Step.CoreLength, length_wCenter (there with localization):
-- here we only need convergence on a given loop.
omit [A.Spry] [MeshCosts.DilationBounds.{1,1}] in
private lemma centerRestrict
    (u : C(Circle, StateSpace A t ι)) (v : (B : DigitBand ι) → C(Circle, A (Labels B)))
    (hv : ∀ B z, v B z = (u z).restrict B) :
    Tendsto (fun B => AmbientSpace.embed t (wCenter (v B))) atTop (𝓝 (wCenter u).val) := by
  let q (B) : C(Circle, AmbientSpace A t ι) :=
    ⟨_, (AmbientSpace.isometry_embed B).continuous.comp (v B).continuous⟩
  have l : Tendsto q atTop (𝓝 (valLoop u)) := by
    refine ContinuousMap.tendsto_iff_tendstoUniformly.mpr (fun a ha => ?_)
    have uniform := AmbientSpace.uniform_restrict
      (isCompact_range (valLoop u).continuous) (by rintro _ ⟨z,rfl⟩; exact lives (u z))
    filter_upwards [uniform a ha] with B h z
    change (_,AmbientSpace.embed t (v B z)) ∈ _
    rw [hv]
    exact h _ ⟨z,rfl⟩
  rw [val_wCenter]
  exact ((lipschitz_wCenter.continuous.tendsto _).comp l).congr fun B =>
    ((AmbientSpace.wMap_embed B).map (v B) (q B) (fun _ => rfl)).symm

open MeasureTheory

lemma Hosts.loopMean {u : T → C(Circle, StateSpace A t ι)}
    (hu : ∀ z, Hosts Ω ρ (fun x => u x z))
    (hs : ∃ d, ∀ z, Ω.Span d (fun x => u x z)) :
    Hosts Ω ρ (fun x => wCenter (u x)) ∧
    Integrable (fun z => total Ω (fun x => u x z)) OAI.Analysis.Harmonic.circleMeasure ∧
    total Ω (fun x => wCenter (u x)) ≤ ∫ z, total Ω (fun x => u x z) ∂OAI.Analysis.Harmonic.circleMeasure := by
  cases nonempty_fintype ι
  obtain ⟨d,hd⟩ := hs
  have hr := (hu 1).mono
  obtain ⟨_,ui⟩ := CostSemicontinuity.loops
    (CostSemicontinuity.casts Ω d charge.valid (monodromy_preserves hr))
    (fun z => (hu z).flat) hd (fun x => (u x).continuous)
  let v (B : DigitBand ι) x : C(Circle, A (Labels B)) :=
    ⟨_, (lipschitz_restrict B).continuous.comp (u x).continuous⟩
  have vs B z : Ω.Span d (fun x => v B x z) :=
    (hd z).post (lipschitz_restrict B)
  have k n := finiteCenter (u := v (radial n))
    (fun z => (hu z).board (.radius n)) ⟨d,vs _⟩
  have m : Manifest Ω ρ (fun n x => wCenter (v (radial n) x)) (fun x => wCenter (u x)) :=
    ⟨hr,
      fun n => ⟨(k n).1, fun x => ⟨t,Arena.caps_wCenter _ (fun z => caps_restrict _ (u x z))⟩⟩,
      ⟨d, fun _ => (span_loop.mpr (vs _)).center⟩,
      fun x => (centerRestrict _ (fun B => v B x) (fun _ _ => rfl)).comp tendsto_radial⟩
  refine ⟨m.hosts,ui,m.hosts.quote.le m tendsto_const_nhds (fun n => ?_)⟩
  exact (k n).2.2.trans (integral_mono (k n).2.1 ui fun z =>
    (hu z).quote.row_le (hu z) (.radius n))

variable [FiniteShiftCosts]

lemma counter : Counter A Ω t ι where
  nonneg hf := ge_of_tendsto' hf.quote
    fun n => (hf.board (.radius n)).total_nonneg
  const := total_const Ω
  restrict R := fun hf => ⟨hf.board R,hf.quote.row_le hf R⟩
  sup hf := hf.quote.sup hf
  convex := Hosts.convexPair
  center := Hosts.loopMean
  frame hf g hg := Regular.same hf (isometry_act hg) (charge.symmetry g hg)
  intertwine := Hosts.intertwining
  reindex e := fun hf =>
    ⟨hf.redirect e,Regular.same hf.span (isometry_reindex e) (tariffs.coherence e)⟩
  tensor hf hg :=
    ⟨hf.tensorWith hg,tendsto_nhds_unique (hf.tensorWith hg).quote
      (hf.quote.tensorWith hg.quote hf hg)⟩
  grade := Hosts.gradePair
  comparison := Hosts.comparePair
  normalized := Hosts.compareNormalized
  slice := Hosts.cut
  rebase := Hosts.offset
  shift hf s := hf.offset _ (t.width_offset s)
  lower hρ := fun hr => fun hf hc => lower_bound (hρ := hρ) hr (fun n => ⟨hf n,hc n⟩)

end StateSpace

theorem StateCosts.of_prerequisites [Arena.Facts] [ArenaPricing] [Expo.FinitePricing] [CircuitInequalities]
    [Expo.CostSemicontinuity.{1}] [StateLaws] [SweepEstimates.{0,1}] [Spring.{1,1}] [MeshCosts.Scale.{1,1}]
    [MeshCosts.UltralimitPullback.{1,0,1}] [MeshCosts.Polish.{1,0}] [MeshCosts.DilationBounds.{1,1}] [FiniteShiftCosts] :
    StateCosts := by
  let : Full :=
    ⟨⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩,
      inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩
  exact {
    labels := IsIntegralRep.labels_apply
    pure_backdrop := by intros; exact pureBackdrop
    pure_pad := by intros; exact purePad
    monodromy := by
      intro _ _ _ _ _ _ _ _ _ _ _ h γ
      exact ⟨StateSpace.wMap_monodromy h γ, StateSpace.monodromy_preserves h γ,
        congrFun (StateSpace.monodromy_coe h γ)⟩
    tariffs := by intros; exact StateSpace.tariffs
    counter := by intros; exact StateSpace.counter }

end OAI.NumberTheory.Transcendence.PeriodBounds
