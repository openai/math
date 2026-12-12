module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.CoupledComparison
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ComplexPoints.ExceptionAvoidance

/-!
# Markov bounds at individual places

Markov inequalities bound the mass of an exceptional set where a
nonnegative test exceeds a threshold. Use these bounds to enforce the
avoidance conditions in the coupled selections.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open OAI.NumberTheory.Transcendence.Schanuel Places Filter OAI.NumberTheory.Transcendence.Schanuel.Calibration

variable {p : ℕ} [Fact p.Prime]

section

variable {B : Place → ℝ} (h : Light B) (hn : ∀ v, 0 ≤ B v)
include h hn

lemma arch_le_mean (μ : Law) : μ.arch (fun σ => B (.arch σ)) ≤ μ.mean B :=
  le_add_of_nonneg_right (μ.fin_nonneg h.fin (fun _ => hn _))

lemma paid_le_mean (μ : ProductFormula.Law p) :
    μ.paid (fun σ => B (ProductFormula.padicPlace σ)) ≤ μ.toLaw.mean B :=
  (le_add_of_nonneg_right (μ.unpaid_nonneg (h.comp ProductFormula.awayPlace) (fun _ => hn _))).trans
    (le_add_of_nonneg_left (μ.arch_nonneg h.arch (fun _ => hn _)))

variable {t : ℝ}

lemma markov_arch (μ : Law) (s : Set Arch) (hs : ∀ σ ∈ s, t ≤ B (.arch σ)) :
    t * μ.mass s ≤ μ.mean B := by
  rw [Law.mass, ← mean_const_mul]
  apply le_trans _ (arch_le_mean h hn μ)
  apply μ.arch_mono (((ArchLogBounded.const _).indicator _).const_mul _) h.arch
  intro σ
  by_cases g : σ ∈ s
  · rw [Set.indicator_of_mem g, mul_one]
    exact hs σ g
  rw [Set.indicator_of_notMem g, mul_zero]
  exact hn _

lemma markov_paid (μ : ProductFormula.Law p) (s : Set (ProductFormula.PadicAlgEquiv p))
    (hs : ∀ σ ∈ s, t ≤ B (ProductFormula.padicPlace σ)) :
    t * μ.mass s ≤ μ.toLaw.mean B := by
  rw [ProductFormula.Law.mass, ← mean_const_mul]
  apply le_trans _ (paid_le_mean h hn μ)
  apply μ.paid_mono (((ProductFormula.PadicLogBounded.const _).indicator _).const_mul _) (h.comp _)
  intro σ
  by_cases g : σ ∈ s
  · rw [Set.indicator_of_mem g, mul_one]
    exact hs σ g
  rw [Set.indicator_of_notMem g, mul_zero]
  exact hn _

end

/-- With unrestricted archimedean mass, focus follows already from avoidance. -/
lemma focus {a : Plan} {f : SelectedScales a} (hf : ComplexPoints.AvoidsSmallExceptions f) : f.Focus := by
  intro c hc hd
  let r := fun n b => {σ | ¬ a.t n b * c n b (.arch σ) ≤ 1 / a.h n ^ 6}
  refine (hf r ?_).mono fun _ hi s => (hi s).mono fun _ hb => not_not.mp hb
  intro ε hε
  filter_upwards [hc, hd.budget.le_inv,
    a.h_grows.eventually (eventually_ge_atTop (1/ε))] with n hn bound he
  filter_upwards [hn, bound] with b hb hlow
  have hm := markov_arch (t := 1 / a.h n ^ 6) (hb.1.const_mul (a.t n b))
    (fun _ => mul_nonneg (a.t_pos ..).le (hb.2 _)) (a.μ n) (r n b)
    (fun _ hs => le_of_not_ge hs)
  rw [mean_const_mul] at hm
  have pos : 0 < a.h n ^ 6 := pow_pos (a.h_pos n) _
  have h0 := hm.trans hlow
  rw [div_mul_eq_mul_div, one_mul, show a.h n ^ 12 = a.h n ^ 6 * a.h n ^ 6 from
    pow_add (a.h n) 6 6, ← div_div,
    div_le_div_iff_of_pos_right pos] at h0
  apply h0.trans
  rw [div_le_iff₀ pos, ← div_le_iff₀' hε]
  exact he.trans (le_self_pow₀ (a.one_lt_h n).le (by decide))

namespace PadicSelection.AgreesWith

open ThermalPrice
variable [HasFullValueGroup] {J : Type} {u : LocalPriceExtension p} {j : CalibrationProblem p} {f : SelectedScales j.plan}
  {l : PadicSelection u j f J} [Fintype J] {w : ℕ → ℕ → J → ℝ} {z : f.I → ℕ → J → ℂˣ}
  (e : l.AgreesWith w z)
include e

lemma choose_same (P : ℕ → ℕ → Place → ℝ → Prop)
    (h : ∀ δ, 0 < δ → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      let n := f.n i
      MatrixHeight.MeanMajorant (j.plan.μ n) (j.common δ n b) (P n b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      ∃ x ≤ j.loc ε (f.n i) b, 0 ≤ x ∧ P (f.n i) b (l.place i b) x := by
  let r := fun n b => {σ : ProductFormula.PadicAlgEquiv p | ¬ ∃ x ≤ j.loc ε n b, 0 ≤ x ∧ P n b (ProductFormula.padicPlace σ) x}
  refine (e.ease r ?_).mono fun _ hi => hi.mono fun _ hb => not_not.mp hb
  intro δ hδ
  filter_upwards [h _ (mul_pos hε hδ)] with i hi
  let n := f.n i
  filter_upwards [hi] with b hb
  obtain ⟨B, hB, hn, hc, hp⟩ := hb
  have m : j.loc ε n b * (j.μ n).mass (r n b) ≤ (j.plan.μ n).mean B :=
    markov_paid hB hn _ _ fun _ hs =>
      le_of_not_ge fun hle => hs ⟨_, hle, hn _, hp _⟩
  apply le_of_mul_le_mul_left _ (j.loc_pos hε n b)
  apply (m.trans hc).trans_eq
  change j.common (ε * δ) n b = j.loc ε n b * (δ * j.massFloor n)
  unfold CalibrationProblem.loc CalibrationProblem.common
  ring

lemma choose_arc (P : ℕ → ℕ → Token p J → Place → ℝ → Prop)
    (h : ∀ δ, 0 < δ → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      let n := f.n i
      MatrixHeight.MeanMajorant (j.plan.μ n) (j.arc δ n b) (P n b (l.token i b)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      ∃ x ≤ j.arc ε (f.n i) b, 0 ≤ x ∧ P (f.n i) b (l.token i b) (.arch (f.σ i () b)) x := by
  let r := fun n b τ => {σ | ¬ ∃ x ≤ j.arc ε n b, 0 ≤ x ∧ P n b τ (.arch σ) x}
  refine (e.archEase r ?_).mono fun _ hi => hi.mono fun _ hb => not_not.mp hb
  intro δ hδ
  filter_upwards [h _ (mul_pos hε hδ)] with i hi
  let n := f.n i
  filter_upwards [hi] with b hb
  obtain ⟨B, hB, hn, hc, hp⟩ := hb
  have m : j.arc ε n b * (j.plan.μ n).mass (r n b (l.token i b)) ≤ (j.plan.μ n).mean B :=
    markov_arch hB hn _ _ fun _ hs =>
      le_of_not_ge fun hle => hs ⟨_, hle, hn _, hp _⟩
  apply le_of_mul_le_mul_left _ (j.arc_pos hε n b)
  apply (m.trans hc).trans_eq
  change j.arc (ε * δ) n b = j.arc ε n b * δ
  unfold CalibrationProblem.arc
  ring

lemma local_same {X Y : ℕ → ℕ → Type}
    [∀ n b, Fintype (X n b)] [∀ n b, Fintype (Y n b)] [∀ n b, DecidableEq (Y n b)]
    (A : ∀ n b, Matrix (X n b) (Y n b) (Laurent J))
    (h : ∀ δ, 0 < δ → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      let n := f.n i
      Laurent.Paid (j.plan.μ n) (j.common δ n b) (A n b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      Laurent.Pays (l.place i b) (j.loc ε (f.n i) b) (A (f.n i) b) :=
  (e.choose_same (fun n b v c => Laurent.Pays v c (A n b)) h hε).mono fun _ hi =>
    hi.mono fun _ ⟨_, hb, _, hp⟩ => hp.mono hb

lemma local_arc {X Y : ℕ → ℕ → Token p J → Type}
    [∀ n b τ, Fintype (X n b τ)] [∀ n b τ, Fintype (Y n b τ)]
    [∀ n b τ, DecidableEq (Y n b τ)]
    (A : ∀ n b τ, Matrix (X n b τ) (Y n b τ) (Laurent J))
    (h : ∀ δ, 0 < δ → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      let n := f.n i
      Laurent.Paid (j.plan.μ n) (j.arc δ n b) (A n b (l.token i b)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      Laurent.Pays (.arch (f.σ i () b)) (j.arc ε (f.n i) b) (A (f.n i) b (l.token i b)) :=
  (e.choose_arc (fun n b τ v c => Laurent.Pays v c (A n b τ)) h hε).mono fun _ hi =>
    hi.mono fun _ ⟨_, hb, _, hp⟩ => hp.mono hb

end PadicSelection.AgreesWith
end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling
