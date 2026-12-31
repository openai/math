module

public import OAI.NumberTheory.Langlands.Tensor.Support.ResultsBasic
import OAI.NumberTheory.Langlands.Tensor.Support.Hinges
import OAI.NumberTheory.Langlands.Tensor.Support.Stone
import OAI.NumberTheory.Langlands.Tensor.Support.Polarization

/-! Uniform approximation of functions of readings by linear combinations of measurements. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.Support

open Finset MeasureTheory Filter
open scoped Classical Topology

variable {ι : Type*} (T : Tests ι)

/-- Linear combinations of measurements. -/
inductive Span : (Sample T → ℝ) → Prop
| zero : Span (fun _ => 0)
| observe (q : Measurement ι) : Span (observe T q)
| add {f g} : Span f → Span g → Span (fun s => f s + g s)
| scale {f} (c : ℝ) : Span f → Span (fun s => c * f s)

variable (B : ℝ)

/-- Uniform approximation on bounded samples. -/
@[expose] def Approx (f : Sample T → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g, Span T g ∧ ∀ s, Cap T B s → |g s - f s| ≤ ε

namespace Approx

variable {T B} {f g : Sample T → ℝ}

lemma closed (h : ∀ ε : ℝ, 0 < ε → ∃ g, Approx T B g ∧
    ∀ s, Cap T B s → |g s - f s| ≤ ε) : Approx T B f := by
  intro ε hε
  obtain ⟨g, hg, eg⟩ := h _ (half_pos hε)
  obtain ⟨a, ha, ea⟩ := hg _ (half_pos hε)
  refine ⟨a, ha, fun s hs => (abs_sub_le _ (g s) _).trans ?_⟩
  linarith [ea s hs, eg s hs]

lemma zero : Approx T B (fun _ => 0) :=
  fun _ he => ⟨_, .zero, fun _ _ => by simpa using he.le⟩

lemma add (hf : Approx T B f) (hg : Approx T B g) :
    Approx T B (fun s => f s + g s) := by
  intro ε hε
  obtain ⟨a, ha, ea⟩ := hf _ (half_pos hε)
  obtain ⟨b, hb, eb⟩ := hg _ (half_pos hε)
  refine ⟨_, ha.add hb, fun s hs => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans (by linarith [ea s hs, eb s hs])

lemma scale (c : ℝ) (hf : Approx T B f) : Approx T B (fun s => c * f s) := by
  intro ε hε
  obtain ⟨a, ha, ea⟩ := hf (ε / (1 + |c|)) (by positivity)
  refine ⟨_, ha.scale c, fun s hs => ?_⟩
  rw [← mul_sub, abs_mul]
  linarith [(le_div_iff₀ (by positivity : 0 < 1 + |c|)).mp (ea s hs), abs_nonneg (a s - f s)]

lemma sum {α : Type*} (F : α → Sample T → ℝ) (h : ∀ i, Approx T B (F i)) (I : Finset α) :
    Approx T B (fun s => ∑ i ∈ I, F i s) := by
  induction I using Finset.induction_on with
  | empty => simpa using (zero (T := T) (B := B))
  | @insert i _ hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

variable (T B) {n : ℕ} (L : Fin n → ι) (k : Fin n → Bool)

private lemma spanPL {p : ℝ → ℝ} (h : PL p) : Continuous p ∧ Span T (raw T L k p) := by
  induction h with
  | shape s => exact ⟨s.cont, Span.observe ⟨n, L, k, s⟩⟩
  | add _ _ u v =>
    rw [funext (raw_add T L k u.1 v.1)]
    exact ⟨u.1.add v.1, u.2.add v.2⟩
  | scale c _ u =>
    rw [funext (raw_smul T L k c _)]
    exact ⟨continuous_const.mul u.1, u.2.scale c⟩

lemma profile {p : ℝ → ℝ} (h : Continuous p) : Approx T B (raw T L k p) := by
  intro ε hε
  obtain ⟨C, hC, hc⟩ := compact_bound (continuous_tally T L k)
  have d : 0 < ε / (1 + |B| ^ n) := by positivity
  obtain ⟨g, pl, e⟩ := pl_approx p h (-C) C (by linarith) d
  obtain ⟨cg, sp⟩ := spanPL T L k pl
  refine ⟨_, sp, fun s hs => ?_⟩
  rw [← raw_sub _ _ _ cg h]
  calc
    _ ≤ _ := raw_le _ _ _ hs (cg.sub h) d.le (fun x => e _ (abs_le.mp (hc x)))
    _ ≤ ε / (1 + |B| ^ n) * (1 + |B| ^ n) := by gcongr; linarith
    _ = ε := div_mul_cancel₀ _ (by positivity)

lemma moment : Approx T B (fun s => ∏ i, reading T s (L i)) := by
  obtain ⟨w, hw⟩ := reading_prod T L
  rw [funext hw]
  exact sum (fun k s => w k * _) (fun k => scale _ (profile _ _ _ k (by fun_prop))) _

lemma readings {p : (ι → ℝ) → ℝ} (h : Continuous p) :
    Approx T B (fun s => p (reading T s)) := by
  choose C hc using (fun i => reading_bound T i B)
  have comp : IsCompact (Set.Icc (-C) C) := isCompact_Icc
  have mem (s) (hs : Cap T B s) : reading T s ∈ Set.Icc (-C) C :=
    ⟨fun i => (abs_le.mp (hc i s hs)).1, fun i => (abs_le.mp (hc i s hs)).2⟩
  apply closed
  intro ε hε
  obtain ⟨g, -, hg, e⟩ := stone (fun i x => x i) continuous_apply (fun _ _ => funext) comp
    (fun g => Approx T B (fun s => g (reading T s)))
    (fun _ => moment T B)
    (fun _ _ _ _ => add) (fun c _ _ => scale c) h hε
  exact ⟨_, hg, fun s hs => e _ (mem s hs)⟩

end Approx

end OAI.NumberTheory.Langlands.Tensor.Support
