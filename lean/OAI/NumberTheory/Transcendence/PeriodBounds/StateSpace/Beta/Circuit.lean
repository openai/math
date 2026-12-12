module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.FiniteShift
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.CompatibleChoice
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Center

/-!
# Energy through the gates

Comparison, slicing, rebase, normalization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Filter Topology
open scoped unitInterval

open Expo TruncationCosts
open scoped Alphabet

theorem FiniteShiftCosts.of_prerequisites [ArenaPricing] [CircuitInequalities] [FinitePricing] :
    FiniteShiftCosts where
  buttons := by
    intro _ A _ _ _ _ _ _ Ω X _ r
    constructor
    · intro f hf s
      have iso : Isometry (fun x : A X => A.shift x s) := .of_dist_eq (fun _ _ => A.dist_shift_shift ..)
      have hg : A.Hosts Ω r (fun x => A.shift (f x) s) :=
        ⟨fun γ x => by rw [hf.eqv, A.run_shift], Regular.post hf.span iso.lipschitzWith⟩
      refine ⟨hg,?_⟩
      -- Same as Arena.Hosts.switch without full Pass.
      rw [hf.cash,hg.cash]
      exact (FinitePricing.schedule Ω _).embedding (A.wMap_shift _) iso hf.tame hg.tame
    · intro s
      have hf : A.Hosts Ω r (fun _ => A.anchor _ s) :=
        ⟨fun γ x => (A.run_anchor _ s).symm, Regular.const _ _⟩
      exact ⟨hf, hf.cash.trans ((FinitePricing.schedule Ω _).const _)⟩
    · intro _ hr f g hf hg
      have m := CircuitInequalities.menu A Ω
      obtain ⟨⟨_,h,he⟩,c⟩ := m.tensor hf hg
      obtain ⟨a,b,u⟩ := m.grade (diffChart _) h (τ := r) (μ := r) (fun γ x => by
        rw [he]
        exact Prod.ext (map_sub (AddMonoidHom.mk' (r γ) (hr γ)) ..).symm rfl)
      exact ⟨a,b,u.trans_eq c⟩

namespace StateSpace
variable [Digit] [Full] [MeshCosts.DilationBounds.{1,1}] {A : Arena} [A.Spry] [A.FlagInterpolation] [A.Fold]
  {t : Therm} {ι : Type} [Finite ι]

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S} {Ω : Expo p}
variable {ρ : deck p → Matrix ι ι ℤ}

variable [FiniteShiftCosts]

omit [MeshCosts.DilationBounds.{1,1}] [A.FlagInterpolation] [A.Fold] in
private lemma compareEntry {hρ : IsIntegralRep ρ}
    {u v : Rolls A ι T} (n : ℕ)
    (hu : Entry Ω hρ (.radius n) (u n))
    (hv : Entry Ω hρ (.radius n) (v n)) :
    Entry Ω hρ (.radius n) (fun x => Arena.lowOut (u n x) (v n x)) ∧
    Entry Ω hρ (.radius n) (fun x => Arena.highOut (u n x) (v n x)) ∧
    A.total Ω (fun x => Arena.lowOut (u n x) (v n x)) +
      A.total Ω (fun x => Arena.highOut (u n x) (v n x)) ≤ bills Ω u n + bills Ω v n := by
  obtain ⟨a,b,c⟩ := (FiniteShiftCosts.buttons A Ω _).comparison
    (fun γ x y => by
      cases nonempty_fintype ι
      simp [hρ.labels_apply])
    hu.hosts hv.hosts
  refine ⟨⟨a,fun x => ?_⟩,⟨b,fun x => ?_⟩,c⟩
  · obtain ⟨_,l⟩ := hu.capped x
    obtain ⟨_,r⟩ := hv.capped x
    have h := l.lowOut r
    exact ⟨⟨_,_,h.ordered⟩,h⟩
  · obtain ⟨_,l⟩ := hu.capped x
    obtain ⟨_,r⟩ := hv.capped x
    have h := l.highOut r
    exact ⟨⟨_,_,h.ordered⟩,h⟩

private lemma compareLaw {hρ : IsIntegralRep ρ}
    {u v : Rolls A ι T} {J K : ℝ}
    (hu : ∀ n, Entry Ω hρ (.radius n) (u n))
    (hv : ∀ n, Entry Ω hρ (.radius n) (v n))
    (su : ∃ d, ∀ n, Ω.Span d (u n)) (sv : ∃ d, ∀ n, Ω.Span d (v n))
    (tu : Tendsto (bills Ω u) atTop (𝓝 J)) (tv : Tendsto (bills Ω v) atTop (𝓝 K))
    {s : Therm} {f : T → StateSpace A t ι} {g : T → StateSpace A s ι}
    (tf : ∀ x, Tendsto (fun n => AmbientSpace.embed t (Arena.lowOut (u n x) (v n x)))
      atTop (𝓝 (f x).val))
    (tg : ∀ x, Tendsto (fun n => AmbientSpace.embed s (Arena.highOut (u n x) (v n x)))
      atTop (𝓝 (g x).val)) :
    Hosts Ω ρ f ∧ Hosts Ω ρ g ∧ total Ω f + total Ω g ≤ J + K := by
  obtain ⟨d,sd⟩ := su
  obtain ⟨e,se⟩ := sv
  obtain ⟨b,db,eb⟩ := Ω.common d e
  have sp n : Ω.Span (forLip 2 Ω b) (fun x => u n x ⊠ v n x) :=
    (((sd n).mono db).pair ((se n).mono eb)).more
      (FieldRecovery.pair_lip (p := fun x y => x ⊠ y) sq_pack)
  have c n := compareEntry n (hu n) (hv n)
  have mf : Manifest Ω ρ (fun n x => Arena.lowOut (u n x) (v n x)) f :=
    ⟨hρ, fun n => (c n).1, ⟨_, fun n =>
      (sp n).post (Arena.short_gradeQ (diffChart _))⟩, tf⟩
  have mg : Manifest Ω ρ (fun n x => Arena.highOut (u n x) (v n x)) g :=
    ⟨hρ, fun n => (c n).2.1, ⟨_, fun n =>
      (sp n).post (Arena.short_gradeK (diffChart _))⟩, tg⟩
  exact ⟨mf.hosts,mg.hosts,
    mf.hosts.quote.add_le mg.hosts.quote mf mg (tu.add tv) fun n => (c n).2.2⟩

variable {f g : T → StateSpace A t ι}

lemma Hosts.comparePair (hf : Hosts Ω ρ f) (hg : Hosts Ω ρ g) :
    Hosts Ω ρ (fun x => (f x).lowOut (g x)) ∧
    Hosts Ω ρ (fun x => (f x).highOut (g x)) ∧
    total Ω (fun x => (f x).lowOut (g x)) +
      total Ω (fun x => (f x).highOut (g x)) ≤ total Ω f + total Ω g :=
  compareLaw hf.manifest.entry hg.manifest.entry hf.manifest.span hg.manifest.span
    hf.quote hg.quote
    (fun x => (tendsto_lowOut (f x) (g x)).comp tendsto_radial)
    (fun x => (tendsto_highOut (f x) (g x)).comp tendsto_radial)

lemma Hosts.cut (hf : Hosts Ω ρ f) (s : t.Span) :
    Hosts Ω ρ (fun x => (f x).sliceLow s) ∧
    Hosts Ω ρ (fun x => (f x).sliceHigh s) ∧
    total Ω (fun x => (f x).sliceLow s) + total Ω (fun x => (f x).sliceHigh s)
      ≤ total Ω f := by
  have k n := (FiniteShiftCosts.buttons A Ω (hf.mono.labels (.radius n))).anchor s
  rw [← add_zero (total Ω f)]
  exact compareLaw (v := fun _ _ => A.anchor _ s) hf.manifest.entry
    (fun n => ⟨(k n).1,fun _ => ⟨t,Arena.caps_anchor A s.2.1 s.2.2⟩⟩) hf.manifest.span
    ⟨Ω.budget_nonempty.some,fun _ => span_const ..⟩ hf.quote
    (tendsto_const_nhds.congr fun n => (k n).2.symm)
    (fun x => (tendsto_sliceLow s (f x)).comp tendsto_radial)
    (fun x => (tendsto_sliceHigh s (f x)).comp tendsto_radial)

lemma Hosts.offset (hf : Hosts Ω ρ f) (s : Therm) (h : s.width = t.width) :
    Hosts Ω ρ (fun x => (f x).rebase s) ∧ total Ω (fun x => (f x).rebase s) = total Ω f := by
  have k R := (FiniteShiftCosts.buttons A Ω _).shift (hf.board R) (s.l - t.l)
  have hg := hosts_of_board hf.mono
    (Regular.post hf.span (isometry_rebase h.symm).lipschitzWith)
    (fun R => by simp_rw [Function.comp_apply, restrict_rebase h.symm]; exact (k R).1)
  refine ⟨hg,tendsto_nhds_unique (hg.quote.congr fun n => ?_) hf.quote⟩
  change rowCost Ω (.radius n) _ = _
  unfold rowCost
  simp_rw [Function.comp_apply, restrict_rebase h.symm]
  exact (k _).2

omit [FiniteShiftCosts] in
lemma Hosts.dilated (hf : Hosts Ω ρ f) (s : ℝ) :
    Hosts Ω ρ (fun x => (f x).dial s) ∧ total Ω (fun x => (f x).dial s) = total Ω f := by
  classical
  cases nonempty_fintype ι
  simp_rw [← act_positive_scalar]
  have h : (Real.exp s • (1 : Matrix ι ι ℝ)).det ≠ 0 := by simp [Real.exp_ne_zero]
  exact ⟨hf.intertwining _ h (by simp),
    Regular.same hf.span (isometry_act h) (charge.symmetry _ h)⟩

lemma Hosts.compareNormalized (hf : Hosts Ω ρ f) (hg : Hosts Ω ρ g) :
    Hosts Ω ρ (fun x => (f x).normalizedLow (g x)) ∧
    Hosts Ω ρ (fun x => (f x).normalizedHigh (g x)) ∧
    total Ω (fun x => (f x).normalizedLow (g x)) +
      total Ω (fun x => (f x).normalizedHigh (g x)) ≤ total Ω f + total Ω g := by
  obtain ⟨a,b,c⟩ := hf.comparePair hg
  unfold normalizedLow normalizedHigh
  refine ⟨(a.dilated _).1,(b.dilated _).1,?_⟩
  rw [(a.dilated _).2,(b.dilated _).2]
  exact c

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
