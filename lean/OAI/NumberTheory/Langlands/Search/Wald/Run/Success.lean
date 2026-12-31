module

public import OAI.MeasureTheory.Langlands.ProductOrZero

public import OAI.NumberTheory.Langlands.Search.Wald.Signal

/-!
# Lower bound on the mass of leaves

For a fixed tuple of winners and bin ("batch"), all leaf probabilities may be
evaluated using the same supply of variables, the signal and null noise. In a lane,
the signal increment is used just when testing a winner; all other increments are
null. Hence the walk and survival lemmas give our success estimate.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Wald.Run

open MeasureTheory.Langlands
open _root_.MeasureTheory

@[expose] public section

abbrev Tests (g n k : ℕ) := (Ax g × Lane g n k) × Turn g n

def nullErr (g n k : ℕ) : ℝ :=
  Fintype.card (Ax g × Lane g n k) *
    ((1 + turns g n) * Real.exp (-((B n : ℝ) ^ 2) / 2))

variable {g n k : ℕ} (r : Run g n k)

/-- All finite numerical hypotheses; the remaining probabilistic input is
a signal realization for each batch. -/
structure Valid : Prop where
  quality : Quality g n r.ε r.z
  null_err : nullErr g n k ≤ r.ε
  base (b b') : r.v b 0 = r.v b' 0
  margin (b a i) : Margin r.ε (r.v b a i) (B n) (turns g n) (r.L a)

def batchMass : ℝ := signalMass g n r.ε r.z * (1 - r.ε)

def variance (w : r.Batch) (a : Ax g) : ℝ :=
  r.v w.1 a (w.2 a).1

def hit (l : r.Leaf) (a : Ax g) (i : Lane g n k) (t : Turn g n) : Prop :=
  i = (l.win a).1 ∧ l.traj a i t = (l.win a).2.castSucc

instance (l : r.Leaf) (a i t) : Decidable (r.hit l a i t) := by
  unfold hit
  infer_instance

lemma batchMass_nonneg (h : r.Valid) : 0 ≤ r.batchMass :=
  mul_nonneg (signalMass_nonneg h.quality) (sub_nonneg.mpr h.quality.ε_lt.le)

lemma valid_sep (h : r.Valid) : r.Separated := separated h.quality.ε_pos h.base

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {G : GSpace μ} {G' : GSpace ν}

/-- Independent null noise. -/
structure Noise (G' : GSpace ν) (b : Bin n) where
  Z : Tests g n k → G'.Var
  diag : GSpace.Diagonal Z (fun j => r.v b j.1.1 j.1.2)

lemma noise_exists (h : r.Valid) (b : Bin n) :
    ∃ (ν : Measure (Tests g n k → ℝ)) (G' : GSpace ν), Nonempty (r.Noise G' b) := by
  obtain ⟨ν, G', Z, hZ⟩ := exists_white (fun j : Tests g n k => r.v b j.1.1 j.1.2)
    (fun _ => (h.margin ..).pos.le)
  exact ⟨_, _, ⟨⟨Z, hZ⟩⟩⟩

variable (w : r.Batch) (s : Signal G w.1 (r.variance w)) (o : r.Noise G' w.1)

/-- The pre-sampled readings, on a proposed leaf. -/
def readings (d : r.Record) (ω : Ω × Ω') : Read g n k → ℝ
  | .test a i t =>
    if r.hit (w, d) a i t then s.H (a, t) ω.1 else o.Z ((a, i), t) ω.2
  | .pilot j => s.P j ω.1
  | .scan j => s.X j ω.1

def mass (d : r.Record) : ℝ :=
  (prodOrZero μ ν).real ((r.readings w s o d) ⁻¹' r.event (w, d))

lemma mass_eq [SFinite ν] (d : r.Record) :
    r.mass w s o d = (μ.prod ν).real ((r.readings w s o d) ⁻¹' r.event (w, d)) := by
  rw [mass, prodOrZero_eq_prod]

end

variable {g n k : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {G : GSpace μ} {G' : GSpace ν}

private lemma slice_lower [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set (Ω × Ω')} {t : Set Ω'}
    (hs : MeasurableSet s) (ht : MeasurableSet t) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ y ∈ t, a ≤ μ.real {x | (x, y) ∈ s}) :
    a * ν.real t ≤ (μ.prod ν).real s := by
  rw [measureReal_def, measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal
    (measure_ne_top (μ.prod ν) _), ENNReal.ofReal_mul ha,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ← setLIntegral_const,
    Measure.prod_apply_symm hs]
  refine le_trans ?_ (setLIntegral_le_lintegral t _)
  exact setLIntegral_mono' ht fun y hy =>
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr (h y hy)

variable (r : Run g n k) (h : r.Valid) (w : r.Batch)
  (s : Signal G w.1 (r.variance w)) (o : r.Noise G' w.1)

private def zNull (y : Ω') (a : Ax g) (i : Lane g n k) (t : Turn g n) : ℝ :=
  o.Z ((a, i), t) y - drift r.ε (r.v w.1 a i)

private def good : Set Ω' :=
  {y | ∀ a i, goodNull r.ε (zNull r w o y a i) (r.L a)}

private lemma measurable_good : MeasurableSet (good r w o) := by
  unfold good zNull
  exact measurableSet_setOfPred.mpr (by fun_prop)

include h in
private lemma good_prob : 1 - r.ε ≤ ν.real (good r w o) := by
  have := G'.prob
  let bad (j : Ax g × Lane g n k) :=
    {y | ¬goodNull r.ε (zNull r w o y j.1 j.2) (r.L j.1)}
  have eq : (good r w o)ᶜ = ⋃ j, bad j := by
    ext
    simp [good, bad]
  rw [sub_le_comm, ← probReal_compl_eq_one_sub (measurable_good r w o), eq]
  refine le_trans ?_ h.null_err
  refine union_bound _ (fun j => ?_)
  have dg : GSpace.Diagonal (fun t => o.Z (j, t)) (fun _ => r.v w.1 j.1 j.2) :=
    ⟨fun t => o.diag.self (j, t),
      fun e => o.diag.off (fun h => e (congrArg Prod.snd h))⟩
  exact prob_not_goodNull dg (B_pos' _).le (turns_pos ..) (h.margin ..)

private def stream (x : Ω) (y : Ω') (a : Ax g) (i : Lane g n k)
    (u : Turn g n → Fin (r.L a + 1)) (t : Turn g n) : ℝ :=
  if i = (w.2 a).1 ∧ u t = (w.2 a).2.castSucc then
    s.H (a, t) x - drift r.ε (r.variance w a)
  else zNull r w o y a i t

private lemma increments_eq (x : Ω) (y : Ω') (d : r.Record) (a : Ax g)
    (i : Lane g n k) :
    r.increments w.1 (r.readings w s o d (x, y)) a i =
      stream r w s o x y a i (d.1 a i) := by
  funext t
  rw [increments, readings, stream]
  by_cases e : r.hit (w, d) a i t
  · rw [ite_eq_left e]
    refine Eq.trans ?_ (ite_eq_left e).symm
    rw [e.1]
    rfl
  · rw [ite_eq_right e]
    exact (ite_eq_right e).symm

private def leafEvent (d : r.Record) :=
  (r.readings w s o d) ⁻¹' r.event (w, d)

private lemma measurable_leafEvent (d) : MeasurableSet (leafEvent r w s o d) := by
  apply (r.measurable_event (w, d)).preimage
  rw [measurable_pi_iff]
  intro j
  cases j <;> simp only [readings]
  · exact Measurable.ite (.const _) (by fun_prop) (by fun_prop)
  · fun_prop
  · fun_prop

include h in
private lemma slice (y : Ω') (hy : y ∈ good r w o) :
    ∃ start, s.success r.ε r.z start ⊆
      {x | (x, y) ∈ ⋃ d, leafEvent r w s o d} := by
  choose start hit using fun a =>
    passes_hit h.quality.ε_pos (hy a (w.2 a).1) (w.2 a).2
  refine ⟨start, ?_⟩
  rintro x ⟨sp, win, surv⟩
  have ok (a i) : ∃ u, passes r.ε (stream r w s o x y a i u) u (r.report w a i) := by
    unfold stream
    by_cases e : i = (w.2 a).1
    · subst i
      simpa [report] using hit a _ (surv a)
    · simpa [report, e] using passes_last (hy a i)
  choose traj pass using ok
  obtain ⟨j, hj⟩ := firstSpike_exists (x := fun i => s.X i x) sp
  refine Set.mem_iUnion.mpr ⟨(traj, j), fun a i => ?_, win, hj⟩
  change passes _ (r.increments w.1 _ _ _) _ _
  rw [increments_eq]
  exact pass a i

include h in
/-- Mass bound for a batch. -/
public lemma success_le_sum :
    r.batchMass ≤ ∑ d, r.mass w s o d := by
  have := G.prob
  have := G'.prob
  simp_rw [mass_eq]
  have nn := signalMass_nonneg h.quality
  calc
    _ ≤ signalMass g n r.ε r.z * ν.real (good r w o) :=
      mul_le_mul_of_nonneg_left (good_prob r h w o) nn
    _ ≤ (μ.prod ν).real (⋃ d, leafEvent r w s o d) := by
      refine slice_lower (.iUnion (measurable_leafEvent r w s o))
        (measurable_good r w o) nn fun y hy => ?_
      obtain ⟨start, hs⟩ := slice r h w s o y hy
      exact (s.success_mass h.quality start).trans (measureReal_mono hs)
    _ ≤ _ := measureReal_iUnion_fintype_le _

end OAI.NumberTheory.Langlands.Search.Wald.Run
