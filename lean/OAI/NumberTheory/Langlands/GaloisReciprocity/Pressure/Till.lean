module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Baseline.LocalAPI
public import OAI.NumberTheory.Langlands.RectReader
import OAI.NumberTheory.Langlands.RectReads
import Mathlib.Tactic.LinearCombination

/-!
# Passive baseline cost in one local window

The cost fed to baseline removal is a quadratic row potential minus
(actual window waste times its conversion factor). It is defined on
all admissible widths over the passive plate scores. Critically, there
is no need to extend the *arithmetic* bills themselves to these widths:
waste is computed in **one** (sufficiently deep) local window.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open Annuli.Baseline MeasureTheory Finset

/-- Score space with order only comparing along lines of fixed P and R. -/
def Glass := Scores

namespace Glass

def scores : Glass → Scores := id

def p (x : Glass) := x.scores.1
def r (x : Glass) := x.scores.2.1
def y (x : Glass) := x.scores.2.2

instance : MeasurableSpace Glass := inferInstanceAs (MeasurableSpace Scores)
instance : StandardBorelSpace Glass := inferInstanceAs (StandardBorelSpace Scores)

theorem meas : Measurable scores := by exact measurable_id
theorem mp : Measurable p := meas.fst
theorem mr : Measurable r := meas.snd.fst
theorem my : Measurable y := meas.snd.snd

instance : PartialOrder Glass where
  le x x' := x.p = x'.p ∧ x.r = x'.r ∧ x.y ≤ x'.y
  le_refl _ := ⟨rfl, rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩
  le_antisymm _ _ h k := Prod.ext h.1 (Prod.ext h.2.1 (h.2.2.antisymm k.2.2))

theorem mono_y : Monotone y := fun _ _ h => h.2.2
theorem mono_r : Monotone r := fun _ _ h => h.2.1.le

end Glass


variable {I B X Y : Type} [Fintype I]
  [CompleteLattice X] [Ranked X] [CompleteLattice Y] [Ranked Y]

/-- Raw waste (before unit conversion). -/
def waste (x : I → X) := (∑ i, rk (x i)) - rk (⨆ i, x i)

lemma waste_super (x y : I → X) :
    waste x + waste y ≤ waste (x ⊓ y) + waste (x ⊔ y) := by
  have e := rk_sup_add_rk_inf (⨆ i, x i) (⨆ i, y i)
  have f : rk (⨆ i, (x ⊓ y) i) ≤ rk ((⨆ i, x i) ⊓ (⨆ i, y i)) :=
    rk_mono (iSup_le fun i => inf_le_inf (le_iSup x i) (le_iSup y i))
  have g : (⨆ i, (x ⊔ y) i) ≤ (⨆ i, x i) ⊔ (⨆ i, y i) :=
    iSup_le fun i => sup_le_sup (le_iSup x i) (le_iSup y i)
  have h : ∑ i, (rk ((x ⊔ y) i) + rk ((x ⊓ y) i)) = ∑ i, (rk (x i) + rk (y i)) :=
    sum_congr rfl fun _ _ => rk_sup_add_rk_inf ..
  simp only [sum_add_distrib] at h
  unfold waste
  linear_combination e + f + rk_mono g - h

lemma reads_waste {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]
    [CutOK X] [CutOK Y] {R : RectReader Ω X Y}
    {x : Ω → I → X} {y : I → Y} (h : ∀ i, R.Reads (fun s => x s i) (y i)) :
    Integrable (fun s => waste (x s)) R.law ∧
    waste y = ∫ s, waste (x s) ∂R.law := by
  have hj := RectReader.reads_iSup h
  have hi : Integrable (fun s => ∑ i, rk (x s i)) R.law :=
    integrable_finsetSum _ (fun i _ => (h i).integrable)
  refine ⟨hi.sub hj.integrable, ?_⟩
  unfold waste
  rw [integral_sub hi hj.integrable, integral_finsetSum _ (fun i _ => (h i).integrable)]
  simp_rw [fun i => (h i).rk_eq, hj.rk_eq]

structure Till (I B X Y : Type) [CompleteLattice X] [Ranked X]
    [CompleteLattice Y] [Ranked Y] where
  bundle : I → B
  slot : I → ℝ → X
  room : B → RectReader Glass X Y

namespace Till

variable (t : Till I B X Y)

omit [Fintype I] in
abbrev law (b : B) : Measure Scores := (t.room b).law

def cell (u : Width B) (i : I) : Y :=
  ⨆ a, (t.room (t.bundle i)).rect (t.slot i a) {s | a ≤ u (t.bundle i) s.scores}

def moment (u : Width B) (b : B) : ℝ := ∫ s, u b s ^ 2 ∂(t.law b)

/-- `q` includes 1/(twice the root count); `v` includes width divided
by the total-block area unit. -/
def cost (q v : ℝ) (u : Width B) :=
  q * (∑ i, t.moment u (t.bundle i)) - v * waste (t.cell u)

def scalar (q v : ℝ) (f : I → ℝ) :=
  q * (∑ i, f i ^ 2) - v * waste (fun i => t.slot i (f i))

structure Good (q v c : ℝ) (χ : B → ℝ) : Prop where
  prob b : IsProbabilityMeasure (t.law b)
  mono i : Monotone (t.slot i)
  v₀ : 0 ≤ v
  nn b : 0 ≤ χ b
  common_rect b b' x (s : Set ℝ) : MeasurableSet s →
    (t.room b).rect x (Glass.p ⁻¹' s) = (t.room b').rect x (Glass.p ⁻¹' s)
  common_p b b' : (t.law b).map Prod.fst = (t.law b').map Prod.fst
  constant z : z ∈ Set.Icc 0 c → t.scalar q v (fun _ => z) = 0
  single (f : B → ℝ) (b : B) z : z ∈ Set.Icc 0 c →
    (∀ j, f j ∈ Set.Icc 0 c) → (∀ j, j ≠ b → f j = z) →
    t.scalar q v (f ∘ t.bundle) = χ b * (f b - z) ^ 2

variable [CutOK X] [CutOK Y]

omit [Fintype I] in
lemma read {u : Width B} {i}
    (hm : Monotone (t.slot i)) (hu : Measurable (u (t.bundle i)))
    (ha : Monotone (u (t.bundle i) ∘ Glass.scores)) :
    (t.room (t.bundle i)).Reads (fun s => t.slot i (u (t.bundle i) s.scores)) (t.cell u i) :=
  RectReader.reads_slit _ (hu.comp Glass.meas) ha hm

variable {t} {q v c : ℝ} {χ : B → ℝ} {u u' : Width B}

private lemma inf_ok (h : Admissible c u) (k : Admissible c u') :
    Admissible c (u ⊓ u') where
  meas b := (h.meas b).inf (k.meas b)
  mono b p r := (h.mono b p r).inf (k.mono b p r)
  range _ _ := ⟨le_inf (h.range ..).1 (k.range ..).1, inf_le_left.trans (h.range ..).2⟩

private lemma sup_ok (h : Admissible c u) (k : Admissible c u') :
    Admissible c (u ⊔ u') where
  meas b := (h.meas b).sup (k.meas b)
  mono b p r := (h.mono b p r).sup (k.mono b p r)
  range _ _ := ⟨(h.range ..).1.trans le_sup_left, sup_le (h.range ..).2 (k.range ..).2⟩

private lemma int (hu : Admissible c u) (b : B) (μ : Measure Scores) [IsFiniteMeasure μ] :
    Integrable (fun s => u b s ^ 2) μ := by
  refine (integrable_const (c ^ 2)).mono' ((hu.meas b).pow_const _).aestronglyMeasurable
    (.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (hu.range b s).1 (hu.range b s).2 _

namespace Good

variable (h : t.Good q v c χ)
include h

lemma reads (hu : Admissible c u) (i) :
    (t.room (t.bundle i)).Reads (fun s => t.slot i (u (t.bundle i) s.scores)) (t.cell u i) := by
  refine t.read (h.mono i) (hu.meas _) ?_
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨rfl,rfl,h₁⟩
  exact hu.mono _ _ _ h₁

lemma submod (hu : Admissible c u) (hk : Admissible c u') :
    t.cost q v (u ⊓ u') + t.cost q v (u ⊔ u') ≤ t.cost q v u + t.cost q v u' := by
  have hui := inf_ok hu hk
  have hus := sup_ok hu hk
  have ei : t.cell (u ⊓ u') = t.cell u ⊓ t.cell u' := by
    funext i
    exact (h.reads hui i).unique (((h.reads hu i).inf (h.reads hk i)).congr
      (.of_forall fun _ => ((h.mono i).map_inf ..).symm))
  have es : t.cell (u ⊔ u') = t.cell u ⊔ t.cell u' := by
    funext i
    exact (h.reads hus i).unique (((h.reads hu i).sup (h.reads hk i)).congr
      (.of_forall fun _ => ((h.mono i).map_sup ..).symm))
  unfold cost
  rw [ei, es, sub_add_sub_comm, sub_add_sub_comm (q * _) (v * waste (t.cell u)),
    ← mul_add, ← mul_add q, ← mul_add v, ← mul_add v]
  refine sub_le_sub (le_of_eq (congrArg _ ?_)) (mul_le_mul_of_nonneg_left (waste_super ..) h.v₀)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have := h.prob (t.bundle i)
  rw [moment, moment, moment, moment, ← integral_add (int hui ..) (int hus ..),
    ← integral_add (int hu ..) (int hk ..)]
  apply integral_congr_ae
  refine .of_forall fun s => ?_
  simp only [Pi.inf_apply, Pi.sup_apply]
  rcases le_total (u (t.bundle i) s) (u' (t.bundle i) s) with e|e
  · rw [inf_eq_left.mpr e, sup_eq_right.mpr e]
  · rw [inf_eq_right.mpr e, sup_eq_left.mpr e, add_comm]

set_option backward.isDefEq.respectTransparency.types false in
omit h in
private lemma pull (b : B) (hu : Admissible c u)
    (hm : ∀ i, t.moment u (t.bundle i) =
      ∫ s, u (t.bundle i) s ^ 2 ∂(t.law b))
    (hr : ∀ i, (t.room b).Reads
      (fun s => t.slot i (u (t.bundle i) s.scores)) (t.cell u i)) :
    t.cost q v u =
      ∫ s, t.scalar q v (fun i => u (t.bundle i) s) ∂(t.law b) := by
  let a : Scores → I → X := fun s i => t.slot i (u (t.bundle i) s)
  obtain ⟨hi,he⟩ := reads_waste hr
  change Integrable (fun s => waste (a s)) (t.law b) at hi
  change _ = ∫ s, waste (a s) ∂(t.law b) at he
  unfold cost
  simp_rw [hm]
  rw [he, ← integral_const_mul, ← integral_finsetSum _ (fun i _ => int hu ..),
    ← integral_const_mul,
    ← integral_sub ((integrable_finsetSum _ (fun i _ => int hu ..)).const_mul q) (hi.const_mul v)]
  rfl

theorem laws [Nonempty B] : Laws c t.law χ (t.cost q v) where
  prob := h.prob
  nonneg := h.nn
  submodular _ _ := h.submod
  common f hm hf := by
    let u : Width B := fun _ s => f s.1
    let b := Classical.ofNonempty (α := B)
    have hu : Admissible c u :=
      ⟨fun _ => hm.comp measurable_fst, fun _ _ => hf _, fun _ _ _ _ _ _ => le_rfl⟩
    rw [pull b hu]
    · change (∫ s : Scores, t.scalar _ _ (fun _ => f s.1) ∂_) = _
      simp_rw [fun s : Scores => h.constant _ (hf s.1), integral_zero]
    · intro i
      let g := fun x => f x ^ 2
      have hg : Measurable g := hm.pow_const _
      have ee j := integral_map (μ := t.law j) measurable_fst.aemeasurable
        (f := g) hg.aestronglyMeasurable
      exact (ee _).symm.trans ((congrArg (fun μ => ∫ x, g x ∂μ)
        (h.common_p _ _)).trans (ee b))
    · intro i
      have e : t.cell u i = ⨆ a,
          (t.room b).rect (t.slot i a) {s | a ≤ u (t.bundle i) s.scores} :=
        iSup_congr fun a => h.common_rect _ _ _ {r | a ≤ f r} (measurableSet_le measurable_const hm)
      rw [e]
      exact RectReader.reads_slit (t.room b) ((hu.meas (t.bundle i)).comp Glass.meas)
        (fun _ _ h => (congrArg f h.1).le) (h.mono i)
  single u hu b z hz ho := by
    rw [pull b hu, ← integral_const_mul]
    · exact integral_congr_ae (.of_forall fun s =>
        h.single (fun j => u j s) b z hz (fun _ => hu.range ..) (fun j hj => ho j hj s))
    · intro i
      by_cases hi : t.bundle i = b
      · rw [hi]; rfl
      have := h.prob b
      have := h.prob (t.bundle i)
      simp [moment, ho _ hi]
    · intro i
      by_cases hi : t.bundle i = b
      · subst b
        exact h.reads hu i
      simp_rw [ho _ hi]
      have r := h.reads hu i
      simp_rw [ho _ hi] at r
      have e : (t.room (t.bundle i)).left (t.slot i z) = (t.room b).left (t.slot i z) := by
        simpa only [Set.preimage_univ, RectReader.rect_univ] using
          h.common_rect (t.bundle i) b (t.slot i z) _ MeasurableSet.univ
      rw [r.unique ((t.room _).reads_left (t.slot i z)), e]
      exact (t.room b).reads_left _

end Good
end Till
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
