module

public import OAI.NumberTheory.Langlands.Win.Raw
import Mathlib.Tactic.LinearCombination

/-!
# Plain copies in a raw window

A grade-preserving rank Hom from a normalized system (e.g. passive
system) into the raw windows of a clocked persistence object.
We express independence at width w between such a copy and some
window cut. For example one may have the specializations of generic
cuts, each independent from a given copy.

This gives restriction (or projection) to a subwindow (or quotient),
relying on independence for just the image (or kernel).
Independence itself transports easily thanks to adjunction for gaps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Win

open scoped Ac

variable {C : Ac.{0}} [Abel C] [Measured C] {X Y : Win C}

structure Copy (S : GradeSys) {X : Win C} (c : Clock X) where
  map (w : PosReal) : S.win w → Raw X w
  mass : S.mass = 1
  length (w x) : rk (map w x) = len C (X 0 w) * rk x
  meet (w x y) : map w (x ⊓ y) = map w x ⊓ map w y
  edge {w : PosReal} {t : ℝ} (ht : 0 ≤ t) (hw : t ≤ w) : map w (S.pref w t) = edge X w t
  layer {w a v} (h : Fits w a v) (x : S.win w) :
    c.layer a v (map w x) = map v (S.layer a v x)

namespace Copy

variable {S : GradeSys} {c : Clock X} {d : Clock Y} (P : Copy S c)

theorem mono (w : PosReal) : Monotone (P.map w) :=
  fun _ _ h => inf_eq_left.mp (by rw [← P.meet, inf_eq_left.mpr h])

@[simp] theorem map_top (w : PosReal) : P.map w ⊤ = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  rw [P.length, S.rk_top, P.mass, mul_one, Sb.rk_top]

@[simp] theorem map_bot (w : PosReal) : P.map w ⊥ = ⊥ := by
  symm
  refine eq_of_le_of_rk_ge bot_le ?_
  rw [P.length, rk_bot, Sb.rk_bot, mul_zero]

theorem join (w : PosReal) (x y : S.win w) :
    P.map w (x ⊔ y) = P.map w x ⊔ P.map w y := by
  symm
  refine eq_of_le_of_rk_ge (sup_le (P.mono w le_sup_left) (P.mono w le_sup_right)) ?_
  have h := rk_sup_add_rk_inf (P.map w x) (P.map w y)
  rw [← P.meet, P.length, P.length, P.length] at h
  rw [P.length]
  refine le_of_eq ?_
  linear_combination len C (X 0 w) * rk_sup_add_rk_inf x y - h

variable {w v : PosReal}

/-- Independence from the copy: intersections have product rank. -/
def Free (U : Raw X w) : Prop :=
  ∀ x, rk (U ⊓ P.map w x) = rk U * rk x

theorem free_left (U : Raw X w) :
    P.Free U ↔ ∀ x, gap (P.map w x) U = gap ⊤ U * rk x := by
  simp only [Free, gap, P.length, Sb.rk_top, top_inf_eq, sub_mul,
    sub_right_inj, inf_comm U]

theorem free_right (U : Raw X w) :
    P.Free U ↔ ∀ x, gap U (P.map w x) = rk U * (1 - rk x) := by
  simp only [Free, gap, mul_sub, mul_one, sub_right_inj]

theorem push_len (f : Mor (X 0 w) (Y 0 w)) (hf : f.Epic) (h : P.Free f.ker)
    (x : S.win w) :
    rk (f.push (P.map w x)) = len C (Y 0 w) * rk x := by
  rw [← f.pull_bot] at h
  have h' := (P.free_left _).mp h x
  rw [← f.gap_gc, ← f.gap_gc, f.push_top, hf.range] at h'
  simpa only [gap, inf_bot_eq, Sb.rk_bot, sub_zero, Sb.rk_top] using h'

theorem pull_len (f : Mor (Y 0 w) (X 0 w)) (hf : f.Monic) (h : P.Free f.range)
    (x : S.win w) :
    rk (f.pull (P.map w x)) = len C (Y 0 w) * rk x := by
  rw [← f.push_top] at h
  have h' := (P.free_right _).mp h x
  have r : rk (f.push ⊤) = len C (Y 0 w) := by
    simpa only [gap, inf_bot_eq, f.pull_bot, hf.ker, Sb.rk_bot, sub_zero, Sb.rk_top]
      using f.gap_gc ⊤ ⊥
  rwa [f.gap_gc, r, gap, top_inf_eq, Sb.rk_top, mul_sub, mul_one, sub_right_inj] at h'

theorem push_meet (f : Mor (X 0 w) (Y 0 w)) (hf : f.Epic) (h : P.Free f.ker)
    (x y : S.win w) :
    f.push (P.map w (x ⊓ y)) = f.push (P.map w x) ⊓ f.push (P.map w y) := by
  refine eq_of_le_of_rk_ge (le_inf (f.push_mono (P.mono w inf_le_left))
    (f.push_mono (P.mono w inf_le_right))) ?_
  have e := rk_sup_add_rk_inf (f.push (P.map w x)) (f.push (P.map w y))
  rw [← f.push_sup, ← P.join, P.push_len f hf h, P.push_len f hf h, P.push_len f hf h] at e
  rw [P.push_len f hf h]
  refine le_of_eq ?_
  linear_combination e - len C (Y 0 w) * rk_sup_add_rk_inf x y

variable [RoomAPI] [LengthComplete C]

theorem rk_layer_eq (d : Clock Y) {r} (hy : Law Y r)
    (π : (w : PosReal) → S.win w → Raw Y w)
    (hl : ∀ w x, rk (π w x) = len C (Y 0 w) * rk x)
    (hm : ∀ w x y, π w (x ⊓ y) = π w x ⊓ π w y)
    (he : ∀ {w : PosReal} {t : ℝ}, 0 ≤ t → t ≤ w → π w (S.pref w t) = Win.edge Y w t)
    {a} (h : Fits w a v) (x : S.win w) :
    rk (d.layer a v (π w x)) = rk (π v (S.layer a v x)) := by
  rw [d.rk_layer hy h, ← he h.end_pos.le h.end_le, ← he h.nonneg h.start_lt.le,
    ← hm, ← hm, hl, hl, hl, hy.len v.property.le, hy.len w.property.le]
  linear_combination -r * S.len_layer h x

section Push

variable {r : ℝ} (hy : Law Y r) (f : Mor X Y) (hf : Sync c d f)
  (he : ∀ a b, (f.seg a b).Epic)
  (hk : ∀ w : PosReal, P.Free (w := w) (f.seg 0 w).ker)

/-- Copy on a quotient by an independent kernel. -/
def push : Copy S d where
  map w x := (f.seg 0 w).push (P.map w x)
  mass := P.mass
  length w := P.push_len _ (he _ _) (hk w)
  meet w := P.push_meet _ (he _ _) (hk w)
  edge ht hw := by rw [P.edge ht hw, push_edge f (he _ _) hw]
  layer h x := by
    refine (eq_of_le_of_rk_ge ?_ ?_).symm
    · rw [← P.layer h]
      exact hf.push_layer h _
    · refine (rk_layer_eq _ hy (fun w x => (f.seg 0 w).push (P.map w x))
        (fun w => P.push_len _ (he _ _) (hk w)) (fun w => P.push_meet _ (he _ _) (hk w))
        ?_ h x).le
      intro w t ht hw
      rw [P.edge ht hw, push_edge f (he _ _) hw]

theorem push_free (V : Raw Y w) (h : P.Free ((f.seg 0 w).pull V)) :
    (P.push hy f hf he hk).Free V := by
  rw [free_left]
  rw [free_left] at h
  simp only [← Mor.gap_gc, Mor.push_top, (he _ _).range] at h
  exact h

end Push

section Pull

variable {r : ℝ} (hx : Exact X) (hy : Law Y r)
  (f : Mor Y X) (hf : Sync d c f)
  (hm : ∀ a b, (f.seg a b).Monic)
  (hk : ∀ w : PosReal, P.Free (w := w) (f.seg 0 w).range)

/-- Copy on an independent subwindow. -/
def pull : Copy S d where
  map w x := (f.seg 0 w).pull (P.map w x)
  mass := P.mass
  length w := P.pull_len _ (hm _ _) (hk w)
  meet w x y := by rw [P.meet, Mor.pull_inf]
  edge ht hw := by rw [P.edge ht hw, pull_edge hy.toExact hx f (hm _ _) ht hw]
  layer h x := by
    refine eq_of_le_of_rk_ge ?_ ?_
    · rw [← P.layer h]
      exact hf.layer_pull h _
    · refine (rk_layer_eq _ hy (fun w x => (f.seg 0 w).pull (P.map w x))
        (fun w => P.pull_len _ (hm _ _) (hk w)) (fun _ _ _ => by rw [P.meet, Mor.pull_inf])
        ?_ h x).ge
      intro w t ht hw
      rw [P.edge ht hw, pull_edge hy.toExact hx f (hm _ _) ht hw]

theorem pull_free (V : Raw Y w) (h : P.Free ((f.seg 0 w).push V)) :
    (P.pull hx hy f hf hm hk).Free V := by
  rw [free_right]
  rw [free_right] at h
  have rV : rk ((f.seg 0 w).push V) = rk V := by
    simpa only [gap, Mor.pull_bot, (hm _ _).ker, inf_bot_eq, Sb.rk_bot, sub_zero]
      using (f.seg 0 w).gap_gc V ⊥
  simp only [Mor.gap_gc, rV] at h
  exact h

end Pull
end Copy
end OAI.NumberTheory.Langlands.Win
