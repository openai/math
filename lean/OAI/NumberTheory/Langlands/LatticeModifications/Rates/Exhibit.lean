module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayBasic

import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.Length.Profile

/-!
# Visibility by clipped length

A window sample at mass `m` is visible at price `u` if it has no
thickness deficit up through width `H-u`; we represent an error
simply as a bound on the missing *length*, with a hard thickness
upper bound `m`. All subobjects here are in a window; no splitting.
This criterion will compose especially smoothly:

* entries can be restricted ("`hereditary`");
* tensoring and masks;
* imprecise bills with no deterioration of mass.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C]
variable {X Y : C}

/-- Length through depth `t`. -/
def through (s : Sb X) (t : ℝ) : ℝ :=
  gap s (spend t s)

/-- Visibility margin for a sample `s` at nonnegative price `u` and mass `m`.
Input errors are absolute lengths. -/
structure Exhibit (H : ℝ) (s : Sb X) (m u ε : ℝ) : Prop where
  price : 0 ≤ u
  cap : thick s ≤ m
  full : m * max (H-u) 0 - through s (H-u) ≤ ε

variable {H : ℝ} {s s' : Sb X} {m u u' ε ε' : ℝ}

theorem through_ker (s : Sb X) (t : ℝ) :
    through s t = rk (s ⊓ (tau t X).ker) := by
  rw [through, gap, inf_eq_right.mpr (spend_le ..), spend]
  exact sub_eq_iff_eq_add'.mpr ((len C).sb_push_add (tau t X) s).symm

theorem through_h (s : Sb X) (t : ℝ) :
    through s t = (len C).h s.obj t := by
  rw [through, gap, inf_eq_right.mpr (spend_le ..), Sb.rk_eq, Sb.rk_eq]
  have e : spend t s = s.incl.push (D t s.obj) := by
    rw [← tau_range, ← Mor.push_top, ← spend, push_spend]
    simp
  rw [e, (len C).sb_push_monic s.incl_monic, Length.sb_D]
  exact sub_sub_cancel _ _

theorem through_nonneg (s : Sb X) (t : ℝ) : 0 ≤ through s t :=
  gap_nonneg ..

theorem through_gap (s v : Sb X) (t : ℝ) :
    through s t ≤ through v t + gap s v := by
  rw [through_ker, through_ker]
  let k := (tau t X).ker
  have h : gap (s ⊓ k) (v ⊓ k) ≤ gap s v := by
    have h := gap_mono_left (inf_le_left (b := k) (a := s)) v
    simpa only [gap, inf_left_comm _ v, inf_right_comm, inf_assoc,
      inf_left_idem, inf_idem, inf_right_idem] using h
  rw [gap_eq] at h
  exact (rk_mono le_sup_left).trans (sub_le_iff_le_add'.mp h)

variable [LocalCore C]

theorem through_cap (h : thick s ≤ m) (t : ℝ) :
    through s t ≤ m * max t 0 := by
  rw [through_h]
  exact ((len C).h_le_profile_mul ..).trans (mul_le_mul_of_nonneg_right h
    (le_max_right ..))

theorem through_diff (h : thick s ≤ m) {t v : ℝ} (ht : t ≤ v) :
    through s v - through s t ≤ m * (v-t) := by
  rw [through_h, through_h]
  exact ((len C).diff_le_profile_mul _ ht).trans (mul_le_mul_of_nonneg_right
    (((len C).profile_le_initial ..).trans h) (sub_nonneg.mpr ht))

theorem Exhibit.err (h : Exhibit H s m u ε) : 0 ≤ ε :=
  le_trans (sub_nonneg.mpr (through_cap h.cap _)) h.full

theorem Exhibit.mass (h : Exhibit H s m u ε) : 0 ≤ m :=
  (thick_nonneg _).trans h.cap

theorem Exhibit.test (h : Exhibit H s m u ε) {t : ℝ} (ht : t ≤ H-u) :
    m*t ≤ through s t + ε := by
  have p : m*(H-u) ≤ through s (H-u) + ε :=
    (mul_le_mul_of_nonneg_left (le_max_left ..) h.mass).trans (sub_le_iff_le_add'.mp h.full)
  linarith only [p, through_diff h.cap ht]

omit [LocalCore C] in
theorem exhibit_of_pos (hu : 0 ≤ u) (cap : thick s ≤ m) (err : 0 ≤ ε)
    (h : u < H → m*(H-u) ≤ through s (H-u) + ε) :
    Exhibit H s m u ε := by
  refine ⟨hu,cap,?_⟩
  rcases lt_or_ge u H with h' | h'
  · rw [max_eq_left (sub_nonneg.mpr h'.le)]
    exact sub_le_iff_le_add'.mpr (h h')
  rw [max_eq_right (sub_nonpos.mpr h'), mul_zero]
  exact (sub_nonpos.mpr (through_nonneg _ _)).trans err

theorem Exhibit.weaken (h : Exhibit H s m u ε) (hu : u ≤ u') (he : ε ≤ ε') :
    Exhibit H s m u' ε' :=
  exhibit_of_pos (h.price.trans hu) h.cap (h.err.trans he)
    (fun _ ↦ (h.test (sub_le_sub_left hu H)).trans (by gcongr))

omit [LocalCore C] in
theorem Exhibit.edit (h : Exhibit H s m u ε) (hs : thick s' ≤ m)
    (gap' : gap s s' ≤ ε') :
    Exhibit H s' m u (ε + ε') := by
  refine ⟨h.price,hs,?_⟩
  linarith only [h.full, through_gap s s' (H-u), gap']

-- Heredity
theorem Exhibit.leak {f : Mor X Y} (h : Exhibit H (f.push s) m u ε)
    (cap : thick s ≤ m) :
    gap (s ⊓ f.ker) (spend (H-u) s) ≤ ε := by
  let t := H-u
  let k := s ⊓ f.ker
  let r := spend t s
  have e : through (f.push s) t ≤ rk s - rk (k ⊔ r) := by
    rw [through, ← push_spend, Mor.gap_gc, Mor.pull_push, gap]
    refine sub_le_sub_left (rk_mono (sup_le (le_inf inf_le_left
      (inf_le_right.trans le_sup_right)) (le_inf (spend_le ..) le_sup_left))) _
  have c := through_cap cap t
  rw [through, gap, inf_eq_right.mpr (spend_le ..)] at c
  change gap k r ≤ _
  rw [gap_eq]
  linarith only [e,c,h.full]

variable {m' : ℝ}

theorem Exhibit.leak_spent {f : Mor X Y} (h : Exhibit H (f.push s) m u ε)
    (cap : thick s ≤ m) (hx : Killed H X) (hu : u ≤ H) :
    rk (spend u (s ⊓ f.ker)) ≤ ε := by
  have e : spend u (spend (H-u) s) = ⊥ := by
    rw [← spend_add h.price (sub_nonneg.mpr hu), add_sub_cancel, spend_killed hx]
  have g : gap (spend u (s ⊓ f.ker)) (spend u (spend (H-u) s)) ≤ ε :=
    ((tau u X).gap_push ..).trans (h.leak cap)
  rwa [e,gap_eq,sup_bot_eq,Sb.rk_bot,sub_zero] at g


omit [LocalCore C] in
private theorem leak_cost (f : Mor X Y) (s : Sb X) (hu : 0 ≤ u) {t : ℝ} (ht : 0 ≤ t) :
    through s (u+t) - through s u ≤ through (f.push s) t + rk (spend u (s ⊓ f.ker)) := by
  let k := s ⊓ f.ker
  let a := k ⊔ spend t s
  have eq : through (f.push s) t = gap s a := by
    rw [through, ← push_spend, Mor.gap_gc, Mor.pull_push, gap, gap,
      inf_eq_right.mpr (show a ≤ s from sup_le inf_le_left (spend_le ..))]
    rw [inf_comm s, sup_inf_assoc_of_le _ (spend_le ..), inf_comm _ s, sup_comm]
  calc
    _ = gap (spend u s) (spend (u+t) s) := by
      rw [through,through,gap,gap,gap,inf_eq_right.mpr (spend_le ..),
        inf_eq_right.mpr (spend_le ..),
        inf_eq_right.mpr (spend_anti (le_add_of_nonneg_right ht) s)]
      ring
    _ ≤ _ := by
      rw [eq]
      refine (gap_triangle _ (spend u a) _).trans
        (add_le_add ((tau u X).gap_push ..) ?_)
      have : spend u a = spend u k ⊔ spend (u+t) s := by
        rw [spend_add hu ht]
        exact (tau u X).push_sup ..
      rw [this, gap_eq,sup_right_idem, ← gap_eq,gap]
      exact sub_le_self _ ((len C).sb_nonneg _)

/-- Hereditary visibility. If a projection exhibits a bigger sample at
a controlled price, it also exhibits any smaller sample with costs
added. No loss from how much larger the bigger sample was (as long
as its own thickness was known) — only the absolute errors add. -/
theorem Exhibit.inherit {f : Mor X Y} (hx : Killed H X)
    (h : Exhibit H s m u ε)
    (hs : s ≤ s') (cap : thick s' ≤ m')
    (h' : Exhibit H (f.push s') m' u' ε') :
    Exhibit H (f.push s) m (u+u') (ε+ε') := by
  refine exhibit_of_pos (add_nonneg h.price h'.price)
    ((thick_push_le ..).trans h.cap) (add_nonneg h.err h'.err) fun hp ↦ ?_
  have t := h.test (show u' + (H - (u+u')) ≤ H-u by linarith)
  have v : rk (spend u' (s ⊓ f.ker)) ≤ ε' :=
    (rk_mono (spend_mono _ (inf_le_inf hs le_rfl))).trans
      (h'.leak_spent cap hx ((le_add_of_nonneg_left h.price).trans hp.le))
  have cost := leak_cost f s h'.price (sub_nonneg.mpr hp.le)
  have q := through_cap h.cap u'
  rw [max_eq_left h'.price] at q
  linarith only [v,t,cost,q]

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
