module

public import OAI.NumberTheory.RankCircuits.Freeze.Query
public import OAI.NumberTheory.RankCircuits.Freeze.Cut
public import OAI.NumberTheory.RankCircuits.Freeze.Wick

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Harp Spectral
open scoped Surf

variable {E : Env}

@[internal] def slat (c : ℕˢ) (i : Pixel E) (y : Hy Z) : Wave E :=
  ★[j := job E](fun p => j.gate c y (p (.inl i)))

theorem slat_zero (c : ℕˢ) (i : Pixel E) : slat c i 0 = 1 := by standardize; funext; simp

private def course (c : ℕˢ) (y : Strings E) (s : Finset (Dot E)) : Wave E :=
  ★[j := job E](fun p => ∏ i ∈ s, j.gate c (y i) (p (.inl i)))

theorem mark_prod (c : ℕˢ) (y : Strings E) :
    mark c y = ∏ i : Dot E, slat c (std i) (y (std i)) := by
  suffices h : ∀ s : Finset (Dot E), course c y s = ∏ i ∈ s, slat c (std i) (y (std i)) by
    rw [← h]
    unfold course; standardize; rfl
  intro s
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    unfold course; standardize; funext; simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ← ih]
    unfold course; standardize; funext; exact Finset.prod_insert hi

/-- Can use the pixel gates in thin waves. -/
@[internal] def Batten (c : ℕˢ) (y : Strings E) :=
  Stringed y ∧ ∀ i, hvHeight E (resolve E c (y i)) ≤ allot

theorem Batten.watch_slat {c : ℕˢ} {y : Strings E} (h : Batten c y) (i) :
    Watch breeze (slat c i (y i)) := by
  refine ⟨by trop,fun p => ?_⟩
  have k : depthN E ^ 4 ≤ watchN := by
    have e : (depthN E : ℝˢ) ^ 4 ≤ watchN := by trop
    standardize with e; exact_mod_cast e
  standardize with h k
  exact (Job.gate_stamp _ c (stringed_main _ _ h.1 i) _).ward.mono k (h.2 i)

theorem Batten.slat_buoy {c : ℕˢ} {y : Strings E} (h : Batten c y) (i) :
    Buoy (slat c i (y i)) :=
  .watch (h.watch_slat i) (by trop)

theorem Batten.mark_buoy {c : ℕˢ} {y : Strings E} (h : Batten c y) :
    Buoy (mark c y) := by rw [mark_prod]; exact .prod (fun _ => h.slat_buoy _) _

open Keys

private theorem stamp {j : Job E} {p : Board j → Grid j.d} {d : ℤ} {u v : Board j → j.K}
    (w : j.Wick (fun i => (p i).val.up) d 0 (u/v)) (k : ℕ) (g : d ≤ 2*k) :
    Cuts k ((basic j false).read ∘ p) ((basic j true).read ∘ p) 1 1 u v := by
  obtain ⟨z,h⟩ := w.below
  have r (b) := (basic j b).reads p (fun i => (p i).val.up) (fun _ => pr_up _)
  exact cuts_unary (h.trans ((r false).cover (r true) (basic_label_ne _) g))

def rungDeg (E : Env) := 3 + E.ℓ^2

private theorem pair_stamp {j : Job E} (c : ℕ) {y z : Z}
    (hy : pr y ∈ j.main) (hz : pr z ∈ j.main) (p : Board j → Grid j.d) :
    Cuts (rungDeg E) ((basic j false).read ∘ (c • p)) ((basic j true).read ∘ (c • p)) 1 1
      ((j.gate c y ∘ p) * (j.gate c z ∘ p)) (j.gate c (y+z) ∘ p) :=
  stamp (d := 3) (Job.wick_pair hy hz c p (fun _ => pr_up _)) _ (by unfold rungDeg; omega)

private theorem step_stamp {j : Job E} {c : ℕ} {y : Z}
    (hy : pr y ∈ j.main) (hc : c * E.ℓ ∣ j.d) (p : Board j → Grid j.d) :
    Cuts (rungDeg E) ((basic j false).read ∘ (c • p)) ((basic j true).read ∘ (c • p)) 1 1
      (j.gate c y ∘ p) (j.gate (c * E.ℓ) y ∘ p) :=
  stamp (Job.wick_step hy hc p (fun _ => pr_up _)) _ (by unfold rungDeg; push_cast; linarith [sq_nonneg (E.ℓ:ℤ)])

theorem cut_pair (c : ℕˢ) (i : Pixel E) {y z : Strings E}
    (hy : Stringed y) (hz : Stringed z) :
    Cut (rungDeg E) (pin c i (std false)) (pin c i (std true)) 1 1
      (slat c i (y i) * slat c i (z i)) (slat c i ((y+z) i)) := by
  rw [pin,pin,test_spike,test_spike]
  standardize with hy hz
  exact pair_stamp c (stringed_main _ _ hy i) (stringed_main _ _ hz i) (fun p => p (.inl i))

theorem cut_step (c : ℕˢ) (i : Pixel E) {y : Strings E} (hy : Stringed y)
    (hc : c * std E.ℓ ∣ masterN E) :
    Cut (rungDeg E) (pin c i (std false)) (pin c i (std true)) 1 1
      (slat c i (y i)) (slat (c * std E.ℓ) i (y i)) := by
  rw [pin,pin,test_spike,test_spike]
  standardize with hy hc
  exact step_stamp (stringed_main _ _ hy i) hc (fun p => p (.inl i))

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
