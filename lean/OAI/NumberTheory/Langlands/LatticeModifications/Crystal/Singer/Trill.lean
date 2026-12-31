module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Tail
public import OAI.NumberTheory.Langlands.Length.Integral

/-!
# Incremental profile

A tag u, charged after a previous tag v, over a floor c. The
incremental profile is the difference of their cumulative profiles
(after projecting off the floor). It integrates to the decrease in the
new gap as we move the tail depth forward. Crucially, it is bounded
by the crown of u modulo any post covered by v.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
open scoped Ac Topology
open MeasureTheory Filter

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] {X : C}
  (c u v : Sb X)

def charge (t : ℝ) := gap (tail t u) (c ⊔ tail t v)

def trill (t : ℝ) :=
  (len C).profile (c.proj.push (u ⊔ v)).obj t - (len C).profile (c.proj.push v).obj t

lemma charge_bot (t) : charge c u ⊥ t = gap (tail t u) c := by
  simp [charge]

lemma charge_eq (t) :
    charge c u v t = gap (tail t (u ⊔ v)) c - gap (tail t v) c := by
  rw [charge, gap_eq, gap_eq, gap_eq, tail_sup, sup_comm c, sup_assoc]
  ring

lemma charge_le {U} (h : u ≤ U) (t) :
    charge c u v t ≤ gap (tail t U) c :=
  (gap_anti_right le_sup_left _).trans (gap_mono_left (tail_mono t h) _)

lemma charge_drop {p} (hp : p ≤ v) {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    charge c u v s - charge c u v (s+t) ∈
      Set.Icc 0 ((len C).h (p.proj.push u).obj t) := by
  unfold charge
  constructor
  · rw [tail_add hs ht, tail_add hs ht]
    apply sub_nonneg.mpr
    refine le_trans (gap_anti_right ?_ _) ((tau t X).gap_push (tail s u) _)
    change tail t _ ≤ _
    rw [tail_sup]
    exact sup_le_sup_right (tail_le ..) _
  rw [h_proj]
  apply sub_le_iff_le_add.mpr
  apply (gap_triangle _ (tail (s+t) u ⊔ (c ⊔ tail s v)) _).trans
  apply add_le_add
  · refine le_trans (gap_anti_right ?_ _) ((tau s X).gap_push _ _)
    change tail s _ ≤ _
    rw [tail_sup, ← tail_add ht hs, add_comm t s]
    exact sup_le (le_sup_of_le_right (le_sup_of_le_right (tail_mono _ hp))) le_sup_left
  · rw [gap_eq, sup_assoc, sup_idem, ← gap_eq]
    refine gap_anti_right (sup_le_sup_left ?_ _) _
    rw [tail_add hs ht]
    exact tail_le ..

variable [(len C).DepthBounded]

lemma integrable_trill (a b) : IntervalIntegrable (trill c u v) volume a b :=
  ((len C).intervalIntegrable_profile _ _ _).sub ((len C).intervalIntegrable_profile _ _ _)

lemma integral_trill {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ t in a..b, trill c u v t = charge c u v a - charge c u v b := by
  rw [charge_eq, charge_eq]
  unfold trill
  rw [intervalIntegral.integral_sub ((len C).intervalIntegrable_profile ..)
    ((len C).intervalIntegrable_profile ..),
    Length.integral_profile _ _ ha hb, Length.integral_profile _ _ ha hb]
  simp only [h_tail]
  ring

lemma trill_bound {p} (hp : p ≤ v) {s} (hs : 0 ≤ s) :
    trill c u v s ∈ Set.Icc 0 (crown (p.proj.push u)) := by
  let slope t := (charge c u v s - charge c u v (s+t)) / t
  have h : Tendsto slope (𝓝[>] 0) (𝓝 (trill c u v s)) := by
    unfold trill
    refine (((len C).tendsto_sec_add _ hs).sub ((len C).tendsto_sec_add _ hs)).congr (fun t ↦ ?_)
    simp only [Length.sec, h_tail, slope, charge_eq, add_sub_cancel_left]
    ring
  constructor
  · apply ge_of_tendsto h
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact div_nonneg (charge_drop _ _ _ hp hs ht.le).1 ht.le
  · refine le_of_tendsto_of_tendsto h ((len C).tendsto_sec _ (le_refl 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Length.sec, Length.h_zero, sub_zero, sub_zero]
    exact div_le_div_of_nonneg_right (charge_drop _ _ _ hp hs ht.le).2 ht.le

lemma charge_cap {p} (hp : p ≤ v) {s w} (hs : 0 ≤ s) (hw : 0 ≤ w) :
    charge c u v s ≤ w * crown (p.proj.push u) + gap (tail (s+w) u) c := by
  have h := ((len C).profile_zero_le_iff (p.proj.push u).obj (crown (p.proj.push u))).mp le_rfl w
  rw [max_eq_left hw] at h
  exact (sub_le_iff_le_add.mp ((charge_drop c u v hp hs hw).2.trans h)).trans
    (by gcongr; exact charge_le _ _ _ le_rfl _)

lemma gap_cap {s w} (hs : 0 ≤ s) (hw : 0 ≤ w) :
    gap (tail s u) c ≤ w * crown u + gap (tail (s+w) u) c := by
  rw [← charge_bot]
  apply (charge_cap c u ⊥ le_rfl hs hw).trans
  gcongr
  exact crown_push ..

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
