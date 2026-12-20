module

public import OAI.NumberTheory.ShaAV.Disc.Budget
public import OAI.NumberTheory.ShaAV.Metric.Aff
public import OAI.NumberTheory.ShaAV.Metric.Group

/-!
# Metric estimates in a coordinate disc

Here we deduce the chordal estimates, including both the direct comparison
of distances and a lower bound on the image, from affine estimates.
-/

public section

open OAI.NumberTheory.RankCircuits.EC (World)

namespace SAV.AV.Params

variable {X : AV} {p : X.Params}

/-- The affine estimates. -/
structure Ready (s : p.System 0) (w : World) (C : ℝ) : Prop extends Budget s w C where
  zero : p.disc w 0 = 0
  ne {t : Fin X.g → ℂ} (ht : w.sup t < solveRadius C) :
    X.coord (p.disc w t) X.den ≠ 0
  eval {t : Fin X.g → ℂ} (ht : w.sup t < solveRadius C) :
    p.eval (p.disc w t) = t
  bound {t : Fin X.g → ℂ} (ht : w.sup t < solveRadius C) :
    w.sup (X.aff (p.disc w t) X.den) ≤ C ^ 2
  lip {t t' : Fin X.g → ℂ} (ht : w.sup t < discRadius C)
      (ht' : w.sup t' < discRadius C) :
    w.sup (X.aff (p.disc w t) X.den - X.aff (p.disc w t') X.den) ≤ C ^ 9 * w.sup (t - t')
  inverse {y : X} (hy : X.coord y X.den ≠ 0)
      (ha : w.sup (X.aff y X.den - X.aff 0 X.den) < solveRadius C)
      (ht : w.sup (p.eval y) < solveRadius C) :
    p.disc w (p.eval y) = y
  analytic (j) :
    w.Analytic (fun _ => solveRadius C) (fun t => X.aff (p.disc w t) X.den j)

variable {s : p.System 0} {w : World} {C : ℝ}

lemma Budget.eval_sub_le (h : Budget s w C) (x y : X) :
    w.sup (p.eval x - p.eval y) ≤ C ^ 2 * w.sup (X.aff x X.den - X.aff y X.den) := by
  let d := X.aff x X.den - X.aff y X.den
  refine w.sup_le (by mist only) fun a => ?_
  rw [Pi.sub_apply, eval_eq, eval_eq, ← Finset.sum_sub_distrib]
  have h0 : 0 ≤ C * w.sup d := by mist only [h.one]
  refine (w.v_sum _ _ h0 ?_).trans ?_
  · intro j _
    rw [← mul_sub, map_mul]
    exact mul_le_mul (h.mat a j) (w.le_sup d j) (w.v.nonneg _) h.pos.le
  · rw [Finset.card_univ]
    change _ ≤ _ * w.sup d
    mist only [h.card, h.one]

namespace Ready

variable (h : Ready s w C) {t t' : Fin X.g → ℂ}

include h

lemma chord_le (ht : w.sup t < discRadius C) (ht' : w.sup t' < discRadius C) :
    X.chord w (p.disc w t) (p.disc w t') ≤ C ^ 10 * w.sup (t - t') :=
  (X.chord_le_aff w (h.ne (h.relax ht)) _).trans (by mist only [h.lip ht ht', h.two])

lemma le_chord (ht : w.sup t < discRadius C) (ht' : w.sup t' < discRadius C) :
    w.sup (t - t') ≤ C ^ 6 * X.chord w (p.disc w t) (p.disc w t') := by
  have u := h.eval_sub_le (p.disc w t) (p.disc w t')
  replace ht := h.relax ht
  replace ht' := h.relax ht'
  rw [h.eval ht, h.eval ht'] at u
  have v := X.aff_sub_le_of_bounds w (h.ne ht) (h.ne ht') (h.bound ht) (h.bound ht')
  mist only [u, v]

lemma surj {y} (hy : X.chord w y 0 < (C ^ 30)⁻¹) :
    ∃ t, w.sup t < discRadius C ∧ p.disc w t = y := by
  have ha0 := w.sup_le h.pos.le h.aff
  have hn0 := h.reg.1
  obtain ⟨hn, ha⟩ := X.aff_bound_of_chord w hn0 ha0 (y := y) (by
    rw [X.chord_comm]
    mist only [h.two, hy])
  have hd : w.sup (X.aff y X.den - X.aff 0 X.den) < (C ^ 27)⁻¹ := by
    mist only [X.aff_sub_le w hn hn0, ha0, ha, hy, h.two]
  have ht : w.sup (p.eval y) < discRadius C := by
    have u := h.eval_sub_le y 0
    rw [eval_zero, sub_zero] at u
    mist only [u, h.one, hd]
  exact ⟨_, ht, h.inverse hn (by mist only [hd, h.one]) (h.relax ht)⟩

variable [MetricKit] [X.Standard] [X.Algebraic]

lemma add_chord_le (x : X) (ht : w.sup t < discRadius C) (ht' : w.sup t' < discRadius C) :
    X.chord w (x + p.disc w t) (x + p.disc w t') ≤ C ^ 11 * w.sup (t - t') :=
  (X.chord_add_left_le ..).trans (by mist only [h.chord_le ht ht', h.slack])

lemma le_add_chord (x : X) (ht : w.sup t < discRadius C) (ht' : w.sup t' < discRadius C) :
    w.sup (t - t') ≤ C ^ 7 * X.chord w (x + p.disc w t) (x + p.disc w t') := by
  have u := X.chord_add_left_le w (-x) (x + p.disc w t) (x + p.disc w t')
  simp only [neg_add_cancel_left] at u
  mist only [u, h.le_chord ht ht', h.slack]

lemma add_surj {x y} (hy : X.chord w y x < discRadius C ^ 2) :
    ∃ t, w.sup t < discRadius C ∧ x + p.disc w t = y := by
  obtain ⟨t, ht, e⟩ := h.surj (y := y - x) (by mist only [X.chord_sub_zero_le w y x, hy, h.slack])
  exact ⟨t, ht, by rw [e, add_sub_cancel]⟩

lemma add_small (x : X) (ht : w.sup t < discRadius C) :
    X.chord w x (x + p.disc w t) < (w.loss 2)⁻¹ := by
  have u := h.add_chord_le (t' := 0) x ht (by simpa using h.disc_pos)
  rw [h.zero, add_zero, sub_zero, X.chord_comm] at u
  mist only [u, ht, h.two]

lemma add_ne {x i} (hi : X.Peak w x i) (ht : w.sup t < discRadius C) :
    X.coord (x + p.disc w t) i ≠ 0 :=
  (hi.aff_bound_of_chord (h.add_small x ht)).1

lemma add_bound {x i} (hi : X.Peak w x i) (ht : w.sup t < discRadius C) (j) :
    w.v (X.aff (x + p.disc w t) i j) ≤ w.loss 2 :=
  (w.le_sup _ j).trans (hi.aff_bound_of_chord (h.add_small x ht)).2

lemma add_peak [OAI.NumberTheory.RankCircuits.Mist.Ultra w.v] {x i} (hi : X.Peak w x i)
    (ht : w.sup t < discRadius C) :
    X.Peak w (x + p.disc w t) i :=
  hi.of_chord_lt_one (by mist only [h.add_small x ht])

end Ready

end SAV.AV.Params
