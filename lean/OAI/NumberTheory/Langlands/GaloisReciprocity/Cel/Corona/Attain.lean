module
import Mathlib.Analysis.Normed.Group.Tannery

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Scale

/-!
# Attainment of samples
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

variable {s : Corona L} {f g : ℕ → Grid L} {Y Z : Grid L}

/-- Convergence and uniform control of samples on the charged spots. -/
structure Calm (s : Corona L) (f : ℕ → Grid L) (Y : Grid L) : Prop where
  tends p : s.m p ≠ 0 → Tendsto (fun n => f n p) atTop (𝓝 (Y p))
  bound : ∃ c, 0 ≤ c ∧ ∀ n p, ‖f n p‖ ≤ c

structure Quiet (s : Corona L) (f : ℕ → Grid L) (Y : Grid L) : Prop
    extends Calm s f Y where
  dom : ∃ b : Spot L → ℝ, Summable b ∧ ∀ n p, s.m p * ‖f n p‖ ≤ b p

lemma calm_sample (s : Corona L) (F) :
    Calm s (fun _ => sample F) (sample F) where
  tends _ _ := tendsto_const_nhds
  bound := by
    obtain ⟨c,hc⟩ := mark_bound F
    exact ⟨_,(norm_nonneg _).trans (hc (.scalar,0)),fun _ => hc⟩

lemma Quiet.add (h : Quiet s f Y) (k : Quiet s g Z) :
    Quiet s (fun n => f n + g n) (Y+Z) where
  tends p hp := (h.tends _ hp).add (k.tends _ hp)
  bound := by
    obtain ⟨a,ha,ha'⟩ := h.bound
    obtain ⟨b,hb,hb'⟩ := k.bound
    exact ⟨_,add_nonneg ha hb,fun _ _ =>
      (norm_add_le ..).trans (add_le_add (ha' ..) (hb' ..))⟩
  dom := by
    obtain ⟨a,ha,ha'⟩ := h.dom
    obtain ⟨b,hb,hb'⟩ := k.dom
    refine ⟨_,ha.add hb,fun n p => le_trans ?_ (add_le_add (ha' n p) (hb' n p))⟩
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) (s.m_pos _)

lemma Quiet.mul (h : Quiet s f Y) (k : Quiet s g Z) :
    Quiet s (fun n => f n * g n) (Y*Z) where
  tends p hp := (h.tends _ hp).mul (k.tends _ hp)
  bound := by
    obtain ⟨a,ha,ha'⟩ := h.bound
    obtain ⟨b,hb,hb'⟩ := k.bound
    exact ⟨_,mul_nonneg ha hb,fun _ _ =>
      (norm_mul_le ..).trans (mul_le_mul (ha' ..) (hb' ..) (norm_nonneg _) ha)⟩
  dom := by
    obtain ⟨a,ha,ha'⟩ := h.bound
    obtain ⟨b,hb,hb'⟩ := k.dom
    refine ⟨_,hb.mul_left a,fun n p =>
      le_trans ?_ (mul_le_mul_of_nonneg_left (hb' n p) ha)⟩
    rw [mul_left_comm a]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right (ha' ..) (norm_nonneg _))) (s.m_pos _)

lemma ratio_tends (h : Calm s f Y) (k : Quiet s g Z) :
    Tendsto (fun n => s.ratio (f n) (g n)) atTop (𝓝 (s.ratio Y Z)) := by
  obtain ⟨a,ha,ha'⟩ := h.bound
  obtain ⟨b,hb,hb'⟩ := k.dom
  apply tendsto_tsum_of_dominated_convergence (hb.mul_left a)
  · intro p
    by_cases hp : s.m p = 0
    · simp [atom,hp]
    exact tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp
      ((h.tends p hp).inner (k.tends p hp)))
  · refine Eventually.of_forall fun n p =>
      (s.atom_le _ _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hb' n p) ha))
    rw [mul_left_comm a]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (ha' ..) (norm_nonneg _)) (s.m_pos _)

structure Tracks (s : Corona L) (u : ℕ → Score L) (Y : Grid L) : Prop where
  quiet : Quiet s (fun n => sample (u n)) Y
  sunny n : Sunny (u n)
  fine n : Fine (u n)

variable {u v : ℕ → Score L}

lemma Tracks.add (h : Tracks s u Y) (k : Tracks s v Z) :
    Tracks s (fun n => u n + v n) (Y+Z) where
  quiet := by simpa only [map_add] using h.quiet.add k.quiet
  sunny n := (h.sunny n).add (k.sunny n)
  fine n := (h.fine n).add (k.fine n)

lemma sample_mul (F G : Score L) : sample (F*G) = sample F * sample G :=
  funext fun _ => mark_mul ..

lemma Tracks.mul (h : Tracks s u Y) (k : Tracks s v Z) :
    Tracks s (fun n => u n * v n) (Y*Z) where
  quiet := by simpa only [sample_mul] using h.quiet.mul k.quiet
  sunny n := (h.sunny n).mul (k.sunny n)
  fine n := (h.fine n).mul_right _

lemma Tracks.q (h : Tracks s u Y) : Tendsto (fun n => s.q (u n)) atTop (𝓝 (s.ratio Y Y)) :=
  ratio_tends h.quiet.toCalm h.quiet

def Attain (s : Corona L) (Y : Grid L) : Prop := ∃ u, Tracks s u Y

lemma Attain.zero : Attain s 0 := by
  refine ⟨fun _ => 0,?_,fun _ => .zero,fun _ => .zero⟩
  simp only [map_zero]
  exact ⟨⟨fun _ _ => tendsto_const_nhds,0,le_rfl,by simp⟩,fun _ => 0,summable_zero,by simp⟩

lemma Attain.add (h : Attain s Y) (k : Attain s Z) : Attain s (Y+Z) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_,h.add k⟩

lemma Attain.sum {α : Type*} {t : Finset α} {Y : α → Grid L} (h : ∀ i ∈ t, Attain s (Y i)) :
    Attain s (∑ i ∈ t, Y i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
