module

public import OAI.NumberTheory.Langlands.Search.Tile.Weights

/-!
# Realizing Wald search masses

The pre-sampled signal gives target cell variables on a winner tuple and bin,
while independent null noise supplies test readings for non-winning candidates.

For each leaf we specify the variable pattern `Voice` that gives readings with
exactly this law. Thus any such pattern realizes the pre-sampled mass for that
leaf. Thinning if necessary within each batch, we get deterministic leaf
masses uniform in the realization with known total per batch.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open _root_.MeasureTheory Wald

variable {g n k : ℕ} {r : Run g n k}

/-- A winning test. -/
abbrev Hit (l : r.Leaf) (j : Test g n k) := r.hit l j.1.1 j.1.2 j.2

abbrev Miss (l : r.Leaf) := {j : Test g n k // ¬ Hit l j}

/-- Combine pixel variables. -/
def play (y : Pixel g n → ℝ) (f : Pixel g n → ℝ) : ℝ :=
  ∑ e, f e * y e

namespace Kits

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Pattern of readings required to realize the pre-sampling. -/
structure Voice (K : Kits g n k) (l : r.Leaf)
    (G : GSpace μ) (x : Ω → Read g n k → ℝ) where
  y : Pixel g n → G.Var
  z : Miss l → G.Var
  diag : GSpace.Diagonal y (fun _ => sand g n)
  other : GSpace.Diagonal z (fun j => K.var l.bin j.val.1.1 j.val.1.2)
  zero (e j) : (y e).cov (z j) = 0
  scan (ω s) : x ω (.scan s) = play (fun e => y e ω) (spike s)
  pilot (ω s) : x ω (.pilot s) = play (fun e => y e ω) (pilot s)

  hit (ω a i t) : r.hit l a i t →
    x ω (.test a i t) = play (fun e => y e ω) (K.marker l.bin ((a,i),t))
  miss (ω a i t) (h : ¬ r.hit l a i t) :
    x ω (.test a i t) = z ⟨((a,i),t),h⟩ ω

/-- Uniform masses, possibly thinned down. -/
structure Tickets (K : Kits g n k) (r : Run g n k) (m : r.Leaf → ℝ) : Prop where
  nonneg (l) : 0 ≤ m l
  batch (w : r.Batch) : ∑ d, m (w,d) = r.batchMass
  prob {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      {l : r.Leaf} {G : GSpace μ} {x} (v : K.Voice l G x) :
    m l ≤ μ.real (x ⁻¹' r.event l)

end Kits
end OAI.NumberTheory.Langlands.Search.Tile
end
end

noncomputable section
namespace OAI.NumberTheory.Langlands.Search
open _root_.MeasureTheory

private lemma same_cov {ι Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {G : GSpace μ} {G' : GSpace ν}
    {X : ι → G.Var} {X' : ι → G'.Var} {s : ι → ℝ}
    (h : GSpace.Diagonal X s) (h' : GSpace.Diagonal X' s) (i j) :
    (X i).cov (X j) = (X' i).cov (X' j) := by
  by_cases e : i = j
  · subst j; rw [h.self, h'.self]
  · rw [h.off e, h'.off e]

private lemma prod_law {ι κ Ω : Type} [MeasurableSpace Ω] [Finite ι] [Finite κ]
    {μ : Measure Ω} {G : GSpace μ}
    (X : ι → G.Var) (Y : κ → G.Var) (ho : ∀ i j, (X i).cov (Y j) = 0) :
    μ.map (fun ω => ((fun i => X i ω), (fun j => Y j ω))) =
      (μ.map (fun ω i => X i ω)).prod (μ.map (fun ω j => Y j ω)) := by
  have := G.prob
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply (by fun_prop) (hs.prod ht),
    Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) ht]
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
  exact GSpace.orthogonal X Y ho hs ht

namespace Tile.Kits
open Wald

variable {g n k : ℕ} {K : Kits g n k} {r : Run g n k}

variable {Ω Ω' Θ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Θ] {μ : Measure Ω} {ν : Measure Ω'} {μ' : Measure Θ}
    {G : GSpace μ} {G' : GSpace ν} {G₂ : GSpace μ'}

private def read (K : Kits g n k) (l : r.Leaf)
    (p : (Pixel g n → ℝ) × (Miss l → ℝ)) : Read g n k → ℝ
  | .scan s => play p.1 (spike s)
  | .pilot s => play p.1 (pilot s)
  | .test a i t => if h : r.hit l a i t then play p.1 (K.marker l.bin ((a,i),t))
      else p.2 ⟨((a,i),t),h⟩

private lemma measurable_read (l : r.Leaf) : Measurable (read K l) := by
  refine measurable_pi_iff.mpr fun j => ?_
  cases j with
  | scan s => simp only [read, play]; fun_prop
  | pilot s => simp only [read, play]; fun_prop
  | test a i t =>
    by_cases h : r.hit l a i t
    · simp only [read, dite_eq_left h, play]
      fun_prop
    simp only [read, dite_eq_right h]
    fun_prop

private lemma Voice.read_eq {l : r.Leaf} {x} (v : K.Voice l G₂ x) (ω) :
    read K l ((fun e => v.y e ω), fun j => v.z j ω) = x ω := by
  funext j
  cases j with
  | scan s => exact (v.scan ω s).symm
  | pilot s => exact (v.pilot ω s).symm
  | test a i t =>
    rw [read]
    split
    · exact (v.hit ω _ _ _ ‹_›).symm
    · exact (v.miss ω _ _ _ ‹_›).symm

@[expose] public def varPlay (Y : Pixel g n → G.Var) (f : Pixel g n → ℝ) :=
  ∑ e, f e • Y e

public lemma varPlay_eq (Y : Pixel g n → G.Var) (f) (ω) :
    varPlay Y f ω = play (fun e => Y e ω) f := by
  rw [varPlay, GSpace.Var.sum_apply]; rfl

public lemma varPlay_cov {Y : Pixel g n → G.Var} (hd : GSpace.Diagonal Y (fun _ => sand g n))
    (f g') : (varPlay Y f).cov (varPlay Y g') = dot f g' := by
  rw [varPlay, varPlay, hd.cov_sums, dot, ← Finset.sum_mul, mul_comm]

private def signal {c} (h : K.Ready c) (hf : Fine g n) (hv : r.v = K.var)
    {Y : Pixel g n → G.Var} (hd : GSpace.Diagonal Y (fun _ => sand g n))
    (w : r.Batch) : Signal G w.1 (r.variance w) where
  X s := varPlay Y (spike s)
  P s := varPlay Y (pilot s)
  H j := varPlay Y (K.marker w.1 ((j.1,(w.2 j.1).1),j.2))
  scan s t := by rw [varPlay_cov hd, hf.spike_dot]
  diag := {
    self j := by rw [varPlay_cov hd, marker_self, Run.variance, hv]
    off hne := by
      rw [varPlay_cov hd]
      exact h.ortho (fun he => hne (Prod.ext he.1 he.2))
  }
  cov u j := by rw [varPlay_cov hd, h.covariance, Run.variance, hv]
  pilot s := by rw [varPlay_cov hd]; exact hf.pilot_le _
  pilot_cov := ⟨_, hf.frac, fun s t => by rw [varPlay_cov hd, dot_pilot]⟩

private lemma Voice.mass_eq {c} (h : K.Ready c) (hf : Fine g n) (hv : r.v = K.var)
    {Y : Pixel g n → G.Var} (hd : GSpace.Diagonal Y (fun _ => sand g n))
    {w : r.Batch} {d : r.Record} {x} (v : K.Voice (w,d) G₂ x) (o : r.Noise G' w.1) :
    μ'.real (x ⁻¹' r.event (w,d)) =
      r.mass w (signal h hf hv hd w) o d := by
  have := G.prob
  have := G'.prob
  let z : Miss (w,d) → G'.Var := fun j => o.Z j.val
  have hz : GSpace.Diagonal z (fun j => K.var w.1 j.val.1.1 j.val.1.2) :=
    ⟨fun j => by rw [← hv]; exact o.diag.self _, fun hne =>
      o.diag.off (fun e => hne (Subtype.ext e))⟩
  let pair := Prod.map (fun ω e => Y e ω) (fun ω j => z j ω)
  have law : μ'.map (fun ω => ((fun e => v.y e ω), (fun j => v.z j ω))) =
      (μ.prod ν).map pair := by
    rw [prod_law v.y v.z v.zero,
      GSpace.law_ext v.y Y (same_cov v.diag hd),
      GSpace.law_ext v.z z (same_cov v.other hz),
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  have rr (ω) : read K (w,d) (pair ω) =
      r.readings w (signal h hf hv hd w) o d ω := by
    funext j
    cases j with
    | scan s => exact (varPlay_eq Y _ _).symm
    | pilot s => exact (varPlay_eq Y _ _).symm

    | test a i t =>
      rw [read, Run.readings]
      split
      next hh =>
        rw [hh.1]
        exact (varPlay_eq Y _ _).symm
      next hh =>
        rfl
  let s := read K (w,d) ⁻¹' r.event (w,d)
  have hs : MeasurableSet s := (r.measurable_event _).preimage (measurable_read _)
  have e := congrArg (fun m => m.real s) law
  rw [prob_map _ (by fun_prop) hs, prob_map _ (by unfold pair; fun_prop) hs] at e
  simpa only [Run.mass_eq, s, Set.preimage_preimage, v.read_eq, rr] using e

private lemma thin {ι : Type} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    {a : ℝ} (ha : 0 ≤ a) (hs : a ≤ ∑ i, f i) :
    ∃ m : ι → ℝ, ∑ i, m i = a ∧ (∀ i, 0 ≤ m i) ∧ ∀ i, m i ≤ f i := by
  rcases ha.eq_or_lt with rfl | h
  · exact ⟨fun _ => 0, by simp, fun _ => le_rfl, hf⟩
  have pos := h.trans_le hs
  refine ⟨fun i => f i * (a / ∑ j, f j), ?_, ?_, ?_⟩
  · rw [← Finset.sum_mul, mul_div_cancel₀ _ pos.ne']
  · exact fun i => mul_nonneg (hf i) (div_nonneg ha pos.le)
  · exact fun i => mul_le_of_le_one_right (hf i) ((div_le_one pos).mpr hs)

public lemma Ready.tickets {c} (h : K.Ready c) (hf : Fine g n)
    (hv : r.v = K.var) (hr : r.Valid) : ∃ m, K.Tickets r m := by
  obtain ⟨μ, G, Y, hd⟩ := exists_white (fun _ : Pixel g n => sand g n)
    (fun _ => hf.sand_pos.le)
  choose ν G' ho using r.noise_exists hr
  let s := signal h hf hv hd
  let o b := (ho b).some
  choose m batch nn le using fun w => thin (fun _ => measureReal_nonneg)
    (r.batchMass_nonneg hr) (r.success_le_sum hr w (s w) (o w.1))
  refine ⟨fun l => m l.1 l.2, fun _ => nn _ _, batch, ?_⟩

  rintro Ω _ _ ⟨w,d⟩ _ _ v
  rw [v.mass_eq h hf hv hd (o w.1)]
  exact le w d

end Tile.Kits
end OAI.NumberTheory.Langlands.Search
