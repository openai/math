module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Testing
public import OAI.NumberTheory.Langlands.Spectral
public import OAI.NumberTheory.Langlands.AutVolume
public import OAI.NumberTheory.Langlands.AutoApprox
public import OAI.NumberTheory.Langlands.UnipPeriodAPI
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.RealizationBasic

/-!
# Testing against products of cusps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

open Filter _root_.MeasureTheory MGL Topology Function
open scoped ComplexConjugate InnerProductSpace

variable {F : Type} [Field F] [NumberField F]
  {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
  {f g : (∀ i, MGL (d i) (Adele F)) → ℂ}

local notation "B" i:max => MGL (d i) (Adele F)
local notation "μ" => Measure.pi (fun i => autoMeasure (d i) F)


structure Good (f : (∀ i, B i) → ℂ) : Prop extends Nice f where
  rational (i) (x : ∀ i, B i) (γ t) :
    f (update x i (rat γ * t)) = f (update x i t)
  centered (i) (x : ∀ i, B i) (a t) :
    f (update x i (split _ F a * t)) = f (update x i t)


omit [Fintype ι] in
lemma Good.pair (hf : Good f) (hg : Good g) :
    Good (fun x => conj (f x) * g x) where
  toNice := hf.toNice.conj.mul hg.toNice
  rational := by intros; rw [hf.rational, hg.rational]
  centered := by intros; rw [hf.centered, hg.centered]

lemma nice_memLp {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    {η : Measure X} [IsFiniteMeasure η] {h : X → ℂ} (hh : Nice h) : MemLp h 2 η :=
  let ⟨_, _, b⟩ := hh.bound
  MemLp.of_bound hh.continuous.aestronglyMeasurable _ (.of_forall b)

lemma Good.right [HasFiniteVolume] [∀ i, NeZero (d i)] (hf : Good f) (a : ∀ i, B i) :
    (∫ x, f (x * a) ∂μ) = ∫ x, f x ∂μ := by
  suffices h : ∀ S : Finset ι, ∀ a : ∀ i, B i, (∀ i ∉ S, a i = 1) →
      (∫ x, f (x * a) ∂μ) = ∫ x, f x ∂μ from h Finset.univ a (by simp)
  intro S
  induction S using Finset.induction with
  | empty =>
    intro a ha
    rw [show a = 1 from funext fun i => ha i (by simp)]
    simp
  | @insert i S _ ih =>
    intro a ha
    let b := update a i 1
    have hb j (hj : j ∉ S) : b j = 1 := by
      by_cases h : j = i
      · subst j; simp [b]
      · simpa [b, h] using ha j (by simpa [h])
    have nc (c : ∀ i, B i) : Nice (fun x => f (x * c)) :=
      hf.toNice.comp (continuous_id'.mul continuous_const)
    rw [← ih b hb]
    refine integral_pi_slice_eq i (nc a) (nc b) fun x => ?_
    have h t : update x i t * a = update (x * a) i (t * a i) := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    have k t : update x i t * b = update (x * a) i t := by
      funext j
      by_cases hj : j = i
      · subst j; simp [b]
      · simp [b, hj]
    simp_rw [h, k]
    have c : Continuous (fun t => f (update (x * a) i t)) :=
      hf.continuous.comp ((continuous_update i).comp
        ((continuous_const (y := x * a)).prodMk continuous_id))
    exact (autoMeasure_right c.stronglyMeasurable (hf.rational i _) (hf.centered i _)
      (a i)).integral_eq

structure Test (F : Type) [Field F] [NumberField F] (n : ℕ) where
  cusp : UCusp F n
  centered : cusp.Centered
  r : CuspRealization cusp.rep

namespace Test

variable {n : ℕ}

abbrev rep (t : Test F n) := t.cusp.rep

lemma unitary (t : Test F n) : t.rep.Unitary := t.cusp.unitary

lemma nice [CuspDecay] [NeZero n] (t : Test F n) (v) : Nice (t.r.form v) := by
  obtain ⟨m, hm, hv⟩ := t.rep.exists_level v
  obtain ⟨_, C, _, h⟩ := t.r.cusp_bound t.unitary t.r.cusp hm
  exact ⟨t.r.continuous v, _, (norm_nonneg _).trans (h v hv 1), h v hv⟩

variable (t : ∀ i, Test F (d i))

def pure (v : ∀ i, (t i).rep.ASmooth) (x : ∀ i, B i) :=
  ∏ i, (t i).r.form (v i) (x i)

lemma good [CuspDecay] [∀ i, NeZero (d i)] (v) : Good (pure t v) where
  toNice := Nice.prod _ fun i => ((t i).nice _).comp (continuous_apply i)
  rational i x γ g := by
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j; simpa using (t i).r.rational (v i) γ g
    · simp [hj]
  centered i x a g := by
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j; simpa using (t i).r.split_inv (t i).centered (v i) a g
    · simp [hj]

omit [DecidableEq ι] in
lemma pure_mul (v) (x g) : pure t v (x*g) =
    pure t (fun i => (t i).rep.aρ (g i) (v i)) x :=
  Finset.prod_congr rfl fun i _ => (t i).r.form_mul ..

end Test


variable [HasFiniteVolume] [HaveAutoApprox] [HaveCuspDecomp] [CuspDecay]

omit [CuspDecay] [HasFiniteVolume] in
lemma test_single {n : ℕ} [NeZero n] {h : MGL n (Adele F) → ℂ}
    (ha : IsAutoL2 h) (hc : IsCuspidal h) (hn : h ≠ 0) :
    ∃ (t : Test F n), ∃ v, (∫ g, conj (t.r.form v g) * h g ∂autoMeasure n F) ≠ 0 := by
  obtain ⟨D⟩ := HaveCuspDecomp.exists_data n F
  obtain ⟨i, hi⟩ := D.proj_ne_zero ha hc hn
  let t : Test F n := ⟨D.cusp i, D.centered i, D.r i⟩
  refine ⟨t, ?_⟩
  by_contra! hzero
  apply hi
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine t.rep.denseRange_aVal.induction_on (p := fun x => ⟪x, D.proj i h⟫_ℂ = 0) _
    (isClosed_eq (continuous_id'.inner continuous_const) continuous_const) fun v => ?_
  rw [← inner_conj_symm, show t.rep.aVal = (D.cusp i).rep.aVal from rfl,
    D.proj_adjoint i ha, ← integral_conj]
  simpa [mul_comm] using hzero v

variable [HaveUnipotentDHaar F] [∀ i, NeZero (d i)]

set_option synthInstance.maxSize 1024 in
lemma Good.test (hf : Good f) (hc : ∀ i x, IsCuspidal (fun t => f (update x i t)))
    {x} (hx : f x ≠ 0) :
    ∃ (t : ∀ i, Test F (d i)), ∃ v, (∫ y, conj (Test.pure t v y) * f y ∂μ) ≠ 0 := by
  let P i (w : B i → ℂ) := ∃ (t : Test F (d i)), ∃ v, w = fun g => conj (t.r.form v g)
  suffices hd : Detects (fun i => autoMeasure (d i) F) f P by
    obtain ⟨w, hw, h⟩ := hd.test hf.toNice hx
    choose t v he using hw
    exact ⟨t, v, by simpa [Test.pure, he] using h⟩
  intro i η _ b hb h hh he hn
  have ha : IsAutoL2 h := by
    refine ⟨hh.continuous, ?_, ?_, nice_memLp hh⟩
    · intros; simp only [he, hf.rational]
    · intros; simp only [he, hf.centered]
  have hc' : IsCuspidal h := by
    intro k l hkl hk hl g
    simp_rw [he]
    let s := Blocks.bin k l hkl
    have := (s.isPeriod_unipotent F).prob
    rw [integral_integral_swap]
    · simp_rw [integral_const_mul]
      have h0 x := hc i x k l hkl hk hl g
      simp [h0]
    · apply Nice.integrable
      apply (hb.comp continuous_snd).mul
      have c : Continuous (fun p : s.unipotent (Adele F) × (∀ i, B i) =>
          (p.2, p.1.val * g)) := by fun_prop
      exact hf.toNice.comp ((continuous_update i).comp c)
  obtain ⟨t, v, hv⟩ := test_single ha hc' hn
  exact ⟨_, ⟨t, v, rfl⟩, (t.nice v).conj, hv⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term
