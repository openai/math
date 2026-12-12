module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.Angle
public import OAI.NumberTheory.Transcendence.VolumeComparison.Probability
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Mass
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Deck
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Direct
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ScoreTests
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArchProb

/-!
# Archimedean reading at arbitrary branches
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Concentration

open MeasureTheory Real Puiseux PeriodBounds ExactCosts
open OAI.NumberTheory.Transcendence.Schanuel.Presentation
open scoped EmbeddingLaw OAI.Analysis.Harmonic

attribute [local instance] archProb

variable {J K : Type} [Fintype J] [Field K] [NumberField K]
  (d : Level) {V : Set RPlace} (r : Roof K V)

abbrev paint : Measure (Palette K d.lam J) :=
  let D := r.sheet d.lam d.lam_pos
  (D.joint none D.arch).prod (hue J)

variable {M : PortLayout} {Y : Finset ℝ} {Q C : Type}
  [Fintype Q] [Fintype C] [Nonempty C] (T : Test M Y Q C J K)
  (e : J → ℕ+) (S : J → ℝ)

/-- Near target on all branches. -/
def Sure (x : ℝ) (z : Palette K d.lam J) : Prop :=
  ∀ θ : J → Circle, (∀ j, θ j ^ (e j : ℕ) = z.2 j) →
    |T.reading (fun x => exp x) (.tinted z.1.1 e S θ) z.1.2
      - T.target r.bench (RingHom.id K) e d.lam S| ≤ x

private abbrev diff (z : Palette K d.lam J) :=
  |T.picture (RingHom.id K) e S (T.wave (fun x => exp x) d.lam) z -
    T.target r.bench (RingHom.id K) e d.lam S|

private theorem sure_iff (x : ℝ) (z : Palette K d.lam J) (hi : T.Inert e S z.1.1)
    (θ : J → Circle) (he : ∀ j, θ j ^ (e j : ℕ) = z.2 j) :
    Sure d r T e S x z ↔ diff d r T e S (z.1,θ) ≤ x := by
  refine ⟨fun h => h θ he, ?_⟩
  intro h ψ hp
  unfold Test.reading Test.vol
  rw [hi.deck _ z.1.2 ψ θ (fun j => by rw [hp, he])]
  exact h

theorem miss_meas (A : Set (K →+* ℂ)) (hi : ∀ σ ∈ A, T.Inert e S σ) (x : ℝ) :
    MeasurableSet {z : Palette K d.lam J | z.1.1 ∈ A ∧ ¬ Sure d r T e S x z} := by
  have g := T.measurable_picture (RingHom.id K) e S _ (t := d.lam)
    (T.scored_exp d.lam_pos le_rfl).nonzero
  have b : Measurable (diff d r T e S) := (g.sub_const _).norm
  convert (measurable_fst.fst (A.toFinite.measurableSet)).inter (measurableSet_le
    (b.comp (measurable_fst.prodMk ((measurable_hueRoot e).comp measurable_snd)))
    (measurable_const (a := x))).compl using 1
  ext z
  exact and_congr_right fun hz =>
    not_congr (sure_iff d r T e S x z (hi _ hz) _ (fun j => phaseRoot_pow (e j) (z.2 j)))

variable {e S d T}

theorem active [MeanEstimate] {N : ℝ} {s : GrowthBudget K e} (hr : T.Ready d N S s)
    (A : Set (K →+* ℂ)) (hg : ∀ σ ∈ A, s.Good S 1 none σ)
    (hi : ∀ σ ∈ A, T.Inert e S σ) {τ : ℝ} (ht : 0 < τ) :
    HP (paint d r) (s.rate d N S 1 / τ)
      (fun z => z.1.1 ∈ A → Sure d r T e S (τ*d.R) z) := by
  let m : Set (Slip K none d.lam) := Prod.fst ⁻¹' A
  have hm : MeasurableSet m := measurable_fst A.toFinite.measurableSet
  have g := (MeanEstimate.lit hr (RingHom.id K) r).arch _
    (T.scored_exp d.lam_pos (div_nonneg d.R_pos.le d.k_pos.le))
    m hm (fun z hz => hg _ hz)
    (.inr ⟨_, T.scored_exp d.lam_pos le_rfl, fun z hz => (hi _ hz).deck _ _⟩)
  have b := g.markov (measurable_fst hm) (mul_pos ht d.R_pos)
  rw [mul_div_mul_right _ _ d.R_pos.ne'] at b
  simp only [HP, Classical.not_imp]
  rw [← ((MeasurePreserving.id _).prod (hue_pow e)).measureReal_preimage
    (miss_meas d r T e S A hi _).nullMeasurableSet]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) b
  rintro z ⟨hz, hn⟩
  refine ⟨hz, le_of_not_ge (fun h => hn ?_)⟩
  exact (sure_iff d r T e S _ _ (hi _ hz) z.2 (fun _ => rfl)).mpr h

variable (d) in
theorem good (s : GrowthBudget K e) (hS : ∀ j, 0 < S j) :
    HP (paint (J := J) d r) (2 * s.delta d.lam d.R S)
      (fun z => s.Good S 1 none z.1.1) := by
  let D := r.sheet d.lam d.lam_pos
  have f : MeasurePreserving (fun z => z.1.1) (paint (J := J) d r) (sky K none) :=
    (D.joint_fst none D.arch).comp measurePreserving_fst
  exact (s.mass_bad none d.lam d.R S f d.lam_pos.le d.R_pos.le hS zero_le_one).trans
    (by rw [one_mul])

theorem reaches [MeanEstimate] {N : ℝ} {s : GrowthBudget K e} (hr : T.Ready d N S s)
    (A : Set (K →+* ℂ))
    (hi : ∀ σ ∈ A, s.Good S 1 none σ → T.Inert e S σ) {τ : ℝ} (ht : 0 < τ) :
    HP (paint d r) (2 * s.delta d.lam d.R S + s.rate d N S 1 / τ)
      (fun z => z.1.1 ∈ A → Sure d r T e S (τ*d.R) z) := by
  have h := active r hr {σ | σ ∈ A ∧ s.Good S 1 none σ}
    (fun _ hz => hz.2) (fun σ hz => hi σ hz.1 hz.2) ht
  exact ((good d r s hr.depth).and h).mono (fun _ hz hz' => hz.2 ⟨hz',hz.1⟩)

end OAI.NumberTheory.Transcendence.VolumeComparison.Concentration
