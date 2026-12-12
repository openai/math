module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.ModeLimit
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Calibration

/-!
# Submean estimates for tangent displacement

Nonnegative convex costs vanishing at the basepoint give displacement bounds. The
submean estimate is preserved under rescaling and taking maxima.
-/

@[expose] public section
noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.LengthTransfer

open Circuit CAT
open scoped unitInterval

variable {Y : Type*} [MetricSpace Y] [Space Y] [WSpace Y]

structure SubmeanCost (b : Y) (Φ : Y → ℝ) : Prop where
  nonneg (x : Y) : 0 ≤ Φ x
  base : Φ b = 0
  lip (x y : Y) : Φ x ≤ Φ y + 2 * dist x y
  chord_le (x y : Y) (t : I) : Φ (chord x y t) ≤ (1 - (t : ℝ)) * Φ x + t * Φ y
  w_le (f : C(Circle, Y)) (a : ℝ) : (∀ z, Φ (f z) ≤ a) → Φ (wCenter f) ≤ a

namespace SubmeanCost

variable {b : Y} {Φ Ψ : Y → ℝ}

lemma sup (h : SubmeanCost b Φ) (g : SubmeanCost b Ψ) : SubmeanCost b (fun x => max (Φ x) (Ψ x)) where
  nonneg x := (h.nonneg x).trans (le_max_left ..)
  base := by rw [h.base, g.base, max_self]
  lip x y := by
    exact max_le ((h.lip x y).trans (add_le_add (le_max_left ..) le_rfl))
      ((g.lip x y).trans (add_le_add (le_max_right ..) le_rfl))
  chord_le x y t := by
    have ht := sub_nonneg.mpr t.2.2
    exact max_le
      ((h.chord_le x y t).trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left ..) ht)
        (mul_le_mul_of_nonneg_left (le_max_left ..) t.2.1)))
      ((g.chord_le x y t).trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right ..) ht)
        (mul_le_mul_of_nonneg_left (le_max_right ..) t.2.1)))
  w_le f a hf := max_le (h.w_le f a fun z => (le_max_left ..).trans (hf z))
    (g.w_le f a fun z => (le_max_right ..).trans (hf z))

lemma pull (h : SubmeanCost b Φ)
    {X : Type*} [MetricSpace X] [Space X] [WSpace X]
    {g : X → Y} {a : X} {c : ℝ}
    (hc : 0 < c) (h0 : g a = b)
    (hd : ∀ x y, dist (g x) (g y) * c = dist x y) (hg : WMap g) :
    SubmeanCost a (fun x => c * Φ (g x)) where
  nonneg x := mul_nonneg hc.le (h.nonneg _)
  base := by rw [h0, h.base, mul_zero]
  lip x y := by
    rw [← hd, mul_comm (dist _ _), mul_left_comm 2, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h.lip ..) hc.le
  chord_le x y t := by
    -- Transport along the chord.
    have hh : g (chord x y t) = chord (g x) (g y) t := by
      apply eq_chord <;> apply le_of_mul_le_mul_right _ hc <;> rw [hd, mul_assoc, hd]
      · exact (dist_chord_left ..).le
      · exact (dist_chord_right ..).le
    rw [hh]
    exact (mul_le_mul_of_nonneg_left (h.chord_le _ _ t) hc.le).trans_eq (by ring)
  w_le f r hr := by
    let v : C(Circle, Y) := ⟨_, hg.continuous.comp f.continuous⟩
    rw [hg.map f v (fun _ => rfl)]
    exact (le_div_iff₀' hc).mp (h.w_le v _ fun z => (le_div_iff₀' hc).mpr (hr z))

end SubmeanCost

open Leakage Presentation MeasureTheory

-- convert integral bound to max bound. Separate to keep defeq checks cheap.
private lemma w_max {Z : Type*} [MetricSpace Z] [WSpace Z] (Φ : Z → Z → ℝ)
    (hc : Continuous (Function.uncurry Φ))
    (f : C(Circle, Z)) (hw : Φ (wCenter f) (wCenter f)
      ≤ ∫ z, Φ (f z) (f z) ∂circleMeasure)
    (a : ℝ) (h : ∀ z, Φ (f z) (f z) ≤ a) :
    Φ (wCenter f) (wCenter f) ≤ a := by
  have hi : Integrable (fun z => Φ (f z) (f z)) circleMeasure :=
    loop_integrable (hc.comp (f.continuous.prodMk f.continuous))
  exact hw.trans (by simpa using integral_mono hi (integrable_const a) h)

lemma submeanCost_of_eventuallyZeroLeakage [ShearLaws] {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w}
    {M V : ThermalReg w} {P : RowMaps E.cold} {f : PostMat (M ◇ V)}
    {α : Type*} {U : Ultrafilter α} [UL.Free U] {o : α → E V}
    (hf : P.EventuallyZeroLeakage M f U o) :
    SubmeanCost (UL.base U o) (fun x => P.limitModeLeak M f x x) where
  nonneg x := hf.nonneg x x
  base := hf.base
  lip x y := by simpa only [max_self] using hf.lip x x y y
  chord_le x y := hf.chord x x y y
  w_le u := w_max _ hf.lipschitz.continuous u (hf.wCenter u u)

open EllipticReturn

variable {A : StateSpace} {X : Type} {ρ : Deck →* Equiv.Perm X} {Δ : A X → ℝ}

lemma SubmeanCost.probe {o : A X} (h : SubmeanCost o Δ)
    (hi : ∀ (e : Equiv.Perm X), (∀ γ, Commute e (ρ γ)) → ∀ x, Δ (run e x) = Δ x) :
    Probe ρ Δ where
  invariant := hi
  w_le := h.w_le
  nonneg := h.nonneg
  lip x y := by
    have h' := h.lip y x
    rw [dist_comm] at h'
    rw [abs_le]
    constructor <;> linarith only [h', h.lip x y, dist_nonneg (x := x) (y := y)]
  chord_le x y t := by
    let r := max (Δ x) (Δ y)
    calc
      _ ≤ _ := h.chord_le x y t
      _ ≤ (1 - (t : ℝ)) * r + t * r :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr t.2.2))
          (mul_le_mul_of_nonneg_left (le_max_right ..) t.2.1)
      _ = r := by ring

variable [A.Buffered] [Alphabet X]

/-- A displacement estimate with a tail error gives the tangent bound at the maximal state. -/
lemma SubmeanCost.tangentBound (h : SubmeanCost (A.anchor X 1) Δ)
    (hi : ∀ (e : Equiv.Perm X), (∀ γ, Commute e (ρ γ)) → ∀ x, Δ (run e x) = Δ x)
    {s : ℝ} (hs : 0 < s)
    (hd : ∀ x, dist (run (ρ M) x) x ≤ 3 * Δ x + 36 * tailNorm (A.anchor X 1) x s) :
    Spinning ρ Δ where
  toProbe := h.probe hi
  spin x hx := by
    let o := A.anchor X 1
    intro ε hε
    obtain ⟨r, hr, hxr⟩ := hx.symm.exists_lt (show 0 < ε / 36 by positivity)
    let t : I := ⟨s / (r + s), by
      constructor
      · positivity
      · exact (div_le_one (by positivity)).mpr (by linarith only [hr])⟩
    have ht : (t:ℝ) * r ≤ s := by
      change s / (r + s) * r ≤ s
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith only [hs]) hs.le
    refine ⟨t, div_pos hs (by positivity), ?_⟩
    have hc := h.chord_le o x t
    rw [h.base, mul_zero, zero_add] at hc
    calc
      _ ≤ _ := hd (chord o x t)
      _ ≤ 3 * (t * Δ x) + 36 * (t * (ε / 36)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num))
          (mul_le_mul_of_nonneg_left ((tailNorm_antitone _ _ ht).trans ?_) (by norm_num))
        rw [tailNorm_chord]
        exact mul_le_mul_of_nonneg_left hxr.le t.2.1
      _ = _ := by ring

end OAI.NumberTheory.Transcendence.Schanuel.LengthTransfer
