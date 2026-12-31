module

public import OAI.NumberTheory.Langlands.Probe.Angles
public import OAI.NumberTheory.Langlands.Probe.Spot
public import OAI.NumberTheory.Langlands.Price.PolyDef
import OAI.NumberTheory.Langlands.Euler.Degree

/-!
# Pricing along half-plane lines
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory Filter Topology

variable {ι : Type}

/-- Affine half-plane through z, shifted by a real offset. -/
def traceAt (z : ι → ℂ) (s : ℝ) (w : ℂ) : ι → ℂ :=
  (fun i => -(spot z s i : ℂ)) + w • (fun i => ((z i).im : ℂ))

lemma traceAt_zero (z : ι → ℂ) : traceAt z 0 Complex.I = z := by
  funext i
  simp [traceAt, spot, mul_comm Complex.I]

lemma traceAt_upper {z : ι → ℂ} (hz : z ∈ upper)
    (s : ℝ) {w : ℂ} (hw : w ∈ Price.uhp) :
    traceAt z s w ∈ upper := by
  intro i
  simpa [traceAt] using mul_pos (show 0 < w.im from hw) (hz i)

lemma traceAt_real (z : ι → ℂ) (s r : ℝ) (i) :
    traceAt z s r i = (-spot z (r+s) i : ℝ) := by
  simp only [traceAt, spot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma traceAt_tendsto (z : ι → ℂ) :
    Tendsto (fun s => traceAt z s Complex.I) (𝓝 0) (𝓝 z) := by
  have c : Continuous (fun s => traceAt z s Complex.I) := by
    unfold traceAt spot
    fun_prop
  simpa only [traceAt_zero] using c.tendsto 0

lemma traceAt_edge (z : ι → ℂ) (s r : ℝ) (i) :
    Tendsto (fun w => traceAt z s w i) (𝓝[Price.uhp] (r : ℂ))
      (𝓝 ((-spot z (r+s) i : ℝ) : ℂ)) := by
  have c : Continuous (fun w => traceAt z s w i) := by unfold traceAt; fun_prop
  rw [← traceAt_real]
  exact (c.tendsto _).mono_left nhdsWithin_le_nhds

lemma between_spot {z : ι → ℂ} (hz : z ∈ upper) {s t : ℝ} (h : s < t) :
    ∃ y : ι → ℚ, (∀ i, spot z t i < real y i) ∧ ∀ i, real y i < spot z s i := by
  have lt (i) : spot z t i < spot z s i :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right h (hz i)) _
  choose y l r using fun i => exists_rat_btwn (lt i)
  exact ⟨y, l, r⟩

variable [Fintype ι] (d : ι → ℕ) {z : ι → ℂ}

lemma trace_right {s r : ℝ} {x : ι → ℝ} (h : ∀ i, spot z (r+s) i < x i) :
    Tendsto (fun w => right d (traceAt z s w) x) (𝓝[Price.uhp] (r : ℂ)) (𝓝 0) :=
  right_tendsto d (v := fun i => -spot z (r+s) i) (traceAt_edge z s r)
    (fun i => sub_pos.mpr (h i))

lemma trace_left (hz : z ∈ upper)
    {s r : ℝ} {x : ι → ℝ} (h : ∀ i, x i < spot z (r+s) i) :
    Tendsto (fun w => left d (traceAt z s w) x) (𝓝[Price.uhp] (r : ℂ)) (𝓝 0) :=
  left_tendsto d (v := fun i => -spot z (r+s) i) (traceAt_edge z s r)
    (mem_of_superset self_mem_nhdsWithin (fun _ hw => traceAt_upper hz s hw))
    (fun i => sub_neg.mpr (h i))

lemma total_le_dim {p : MvPolynomial ι ℂ} (h : ∀ i, p.degreeOf i ≤ d i) :
    p.totalDegree ≤ dim d := by
  refine Finset.sup_le (fun m hm => ?_)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_le_sum (fun i _ => MvPolynomial.degreeOf_le_iff.mp (h i) m hm)

variable {d} {A C : TriCat.{0}} {Γ : (ι → ℚ) → C ⥤ A} {P : Price A}
  {V : (ι → ℂ) → Price C}

lemma View.linearPath (h : View d Γ P V) (x v : ι → ℂ) {s : Set ℂ}
    (g : Set.MapsTo (fun w => x + w • v) s upper) :
    Price.IsPolyOn (fun w => V (x + w • v)) s (dim d) := by
  choose p deg _ eval using h.charge
  refine ⟨(fun X => Euler.line (-x) (-v) (p X)), ?_, ?_, ?_⟩
  · exact h.continuousOn.comp (by fun_prop) g
  · intro w hw X
    rw [eval X _ (g hw), Euler.eval_line, smul_neg, neg_add]
  · exact fun X => (Euler.natDegree_line_le ..).trans (total_le_dim d (deg X))

lemma View.poly_trace (h : View d Γ P V) (hz : z ∈ upper) (s : ℝ) :
    Price.IsPolyOn (fun w => V (traceAt z s w)) Price.uhp (dim d) :=
  h.linearPath _ _ (fun _ h => traceAt_upper hz s h)

lemma View.trace_tendsto (h : View d Γ P V) (hz : z ∈ upper) :
    Tendsto (fun s => V (traceAt z s Complex.I)) (𝓝 0) (𝓝 (V z)) := by
  refine (h.continuousOn z hz).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨traceAt_tendsto z, Eventually.of_forall (fun s => ?_)⟩)
  exact traceAt_upper hz s (by show 0 < Complex.I.im; simp)

end OAI.NumberTheory.Langlands.Probe
