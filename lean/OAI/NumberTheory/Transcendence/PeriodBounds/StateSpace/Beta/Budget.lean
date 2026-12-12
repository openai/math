module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Tariff
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.LipschitzFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.BallEstimates

/-!
# Regularity budgets

Solution helpers for Lipschitz fields in the common language `Expo`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Expo

open SurfaceEnergy SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped OAI.NumberTheory.Transcendence.Schanuel ENNReal NNReal

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}

lemma reg (Ω : Expo p) : Reg p := by
  cases Ω with
  | shore g hp => exact hp.reg
  | stage hp => exact hp

lemma budget_nonempty (Ω : Expo p) : Nonempty Ω.Budget := by
  have := Ω.reg.base_connected
  cases Ω with
  | shore g hp =>
    obtain ⟨d,_⟩ := Depth.exists_ge g 0
    exact ⟨d⟩
  | stage => exact ⟨(0 : ℝ≥0)⟩

variable {Ω : Expo p} {X Y : Type*} [MetricSpace X] [MetricSpace Y]

lemma span_const (b : Ω.Budget) (x : X) : Ω.Span b (fun _ => x) := by
  cases Ω with
  | shore g => exact Depth.span_const b g p x
  | stage =>
    intro
    exact fun _ _ _ _ => by simp

lemma Span.post {b : Ω.Budget} {f : T → X} {i : X → Y}
    (hf : Ω.Span b f) (hi : LipschitzWith 1 i) : Ω.Span b (i ∘ f) := by
  cases Ω with
  | shore => exact Depth.Span.nonexp hf (fun x y => by simpa using hi.dist_le_mul x y)
  | stage =>
    intro j
    simpa only [one_mul, Function.comp_assoc] using hi.comp_lipschitzOnWith (hf j)

lemma Span.pair {b : Ω.Budget} {f : T → X} {g : T → Y}
    (hf : Ω.Span b f) (hg : Ω.Span b g) :
    Ω.Span b (fun x => (f x, g x)) := by
  cases Ω with
  | shore => exact Depth.Span.pair hf hg
  | stage =>
    intro j
    simpa only [max_self, Function.comp_def] using (hf j).prodMk (hg j)

def Le : (Ω : Expo p) → Ω.Budget → Ω.Budget → Prop :=
  rec (motive := fun Ω => Ω.Budget → Ω.Budget → Prop)
    (fun g _ d e => ∀ x, Depth.bound d g x ≤ Depth.bound e g x)
    (fun _ _ _ _ _ _ _ _ _ _ _ => (· ≤ · : ℝ≥0 → ℝ≥0 → Prop))

lemma Span.mono {d e : Ω.Budget} {f : T → X} (hf : Ω.Span d f)
    (h : Ω.Le d e) : Ω.Span e f := by
  cases Ω with
  | shore => exact Depth.Span.mono hf h
  | stage => exact fun i => (hf i).weaken h

-- see `Admissible.common` for the depth argument (same and similar code)
lemma common (d e : Ω.Budget) : ∃ b, Ω.Le d b ∧ Ω.Le e b := by
  have := Ω.reg.base_connected
  cases Ω with
  | shore g =>
    obtain ⟨b,h⟩ := Depth.exists_add d e g
    exact ⟨b, fun x => (le_add_of_nonneg_right (Depth.bound_pos e g x).le).trans (h x),
      fun x => (le_add_of_nonneg_left (Depth.bound_pos d g x).le).trans (h x)⟩
  | stage =>
    change ℝ≥0 at d e
    exact ⟨max d e, le_max_left d e, le_max_right d e⟩

def forLip (c : ℝ≥0) : (Ω : Expo p) → Ω.Budget → Ω.Budget :=
  rec (motive := fun Ω => Ω.Budget → Ω.Budget)
    (fun _ _ (d : Depth S) =>
      {d with C := (c+1 : ℝ) * d.C, pos := mul_pos (by positivity) d.pos})
    (fun _ _ _ _ _ _ _ _ _ _ _ (d : ℝ≥0) => c * d)

lemma Span.more {d : Ω.Budget} {f : T → X} {i : X → Y} {c : ℝ≥0}
    (hf : Ω.Span d f) (hi : LipschitzWith c i) :
    Ω.Span (Ω.forLip c d) (i ∘ f) := by
  cases Ω with
  | shore g =>
    intro x
    have h := (Tilt.of_le (Eventually.of_forall
        (fun a : T × T => hi.dist_le_mul (f a.1) (f a.2))) (fun _ => dist_nonneg)).trans
      (ConformalMetric.BondDomination.tilt (hf x)) c.coe_nonneg
    apply Tilt.mono h
    apply (mul_le_mul_of_nonneg_right (show (c:ℝ) ≤ c+1 by linarith)
      (Depth.bound_pos d g (p x)).le).trans_eq
    exact (mul_assoc ..).symm
  | stage => exact fun j => hi.comp_lipschitzOnWith (hf j)

lemma span_loop {d : Ω.Budget} {u : T → C(Circle, X)} :
    Ω.Span d u ↔ ∀ z, Ω.Span d (fun x => u x z) := by
  have := Ω.reg.base_connected
  cases Ω with
  | shore _ hp => exact Depth.span_continuousMap hp.reg.cover.isLocalHomeomorph
  | stage => exact CoverCosts.loopLip_iff

lemma Span.center [WSpace X] {d : Ω.Budget} {u : T → C(Circle, X)}
    (hu : Ω.Span d u) : Ω.Span d (fun x => wCenter (u x)) :=
  hu.post lipschitz_wCenter

lemma span_lim {d : Ω.Budget}
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {Z : ι → Type*} [∀ i, MetricSpace (Z i)]
    {f : (i : ι) → T → Z i} (hf : ∀ᶠ i in l, Ω.Span d (f i))
    {F : T → X}
    (hF : ∀ x y, Tendsto (fun i => dist (f i x) (f i y)) l (𝓝 (dist (F x) (F y)))) :
    Ω.Span d F := by
  have := Ω.reg.base_connected
  cases Ω with
  | shore _ hp => exact Depth.span_lim hp.reg.cover.isLocalHomeomorph hf hF
  | stage =>
    intro j
    exact LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      le_of_tendsto (hF _ _) (hf.mono fun i hi => (hi j).dist_le_mul _ hx _ hy)

open scoped unitInterval

lemma short_chord [Space X] (t : I) : LipschitzWith 1 (fun p : X × X => chord p.1 p.2 t) := by
  rw [show (1 : ℝ≥0) =
    ⟨1 - (t : ℝ),sub_nonneg.mpr t.2.2⟩ + ⟨(t : ℝ),t.2.1⟩ from NNReal.eq (sub_add_cancel ..).symm]
  refine LipschitzWith.uncurry (f := fun (a b : X) => chord a b t)
    (fun y => .of_dist_le_mul fun a b => ?_)
    (fun x => .of_dist_le_mul fun a b => ?_)
  · simpa using! dist_chord_le a y b y t
  · simpa using! dist_chord_le x a x b t

lemma Span.chord [Space X] {d : Ω.Budget} {f g : T → X}
    (hf : Ω.Span d f) (hg : Ω.Span d g) (t : I) :
    Ω.Span d (fun x => chord (f x) (g x) t) :=
  (hf.pair hg).post (short_chord t)

abbrev Regular (Ω : Expo p) (f : T → X) : Prop := ∃ d, Ω.Span d f

namespace Regular

lemma const (Ω : Expo p) (x : X) : Ω.Regular (fun _ => x) :=
  let ⟨d⟩ := Ω.budget_nonempty
  ⟨d, span_const ..⟩

variable {f : T → X}

lemma post (hf : Ω.Regular f) {i : X → Y} {c : ℝ≥0} (hi : LipschitzWith c i) :
    Ω.Regular (i ∘ f) :=
  let ⟨_,h⟩ := hf
  ⟨_, h.more hi⟩

lemma pair (hf : Ω.Regular f) {g : T → Y} (hg : Ω.Regular g) :
    Ω.Regular (fun x => (f x,g x)) :=
  let ⟨d,h⟩ := hf
  let ⟨e,k⟩ := hg
  let ⟨b,hb,kb⟩ := common d e
  ⟨b, (h.mono hb).pair (k.mono kb)⟩

lemma chord [Space X] (hf : Ω.Regular f) {g : T → X} (hg : Ω.Regular g) (t : I) :
    Ω.Regular (fun x => chord (f x) (g x) t) :=
  (hf.pair hg).post (short_chord t)

end Regular

end OAI.NumberTheory.Transcendence.PeriodBounds.Expo
