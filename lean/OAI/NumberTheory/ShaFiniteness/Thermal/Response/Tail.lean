module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Response.Limit

/-!
## Tangent exercise inequalities

For a strike z also read response to the positive excess. This
majorizes (in increments) both zero and the response to the signed
excess. It pays exactly on the strike gate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ) (l : Option ι) {c : ℝ}

/-- Response to the positive excess. -/
def tail (c z : ℝ) := r.resp n l c (shift (D.probe l) (-z) ⊔ 0)

/-- Total at any scale. -/
def premium (z : ℝ) := r.ν l ⊤ * D.law l (fun x => max (D.X x - z) 0)

/-- Probe strike cut lifted to the tangent. -/
def strike (z : ℝ) := r.gate n (cut (D.probe l) z)

@[simp] lemma h_strike (z) : r.h (r.strike n l z) = 0 := r.h_gate ..

@[simp] lemma tail_bot (c z) : r.tail n l c z ⊥ = 0 := r.resp_bot ..

lemma tail_mono (hc : 0 < c) (z) : Monotone (r.tail n l c z) := by
  intro x y h
  have t := r.resp_mono n l hc capped_zero (((D.probe_cap l).shift (-z)).sup capped_zero)
    le_sup_right (Seg.mk h)
  simpa [Seg.d] using! t

lemma tail_anti (hc : 0 < c) {s t : ℝ} (h : s ≤ t) (I : Seg r.Tan) :
    I.d (r.tail n l c t) ≤ I.d (r.tail n l c s) :=
  r.resp_mono n l hc (((D.probe_cap l).shift _).sup capped_zero)
    (((D.probe_cap l).shift _).sup capped_zero)
    (sup_le_sup (monotone_shift _ (neg_le_neg h)) le_rfl) I

lemma tail_dominates (hc : 0 < c) (z) (I : Seg r.Tan) :
    I.d (r.P n l c) - z * I.d (r.ν l) ≤ I.d (r.tail n l c z) := by
  have cp := (D.probe_cap l).shift (-z)
  refine le_trans ?_ (r.resp_mono n l hc cp (cp.sup capped_zero) le_sup_left I)
  simp only [Seg.d, P, r.resp_shift n l hc (D.probe_cap l)]
  exact le_of_eq (by ring)

lemma tail_double (hc : 0 < c) (z) (I : Seg r.Tan) :
    I.d (r.tail n l c z) ≤ 2 * I.d (r.tail n l (2*c) z) := by
  have cp := ((D.probe_cap l).shift (-z)).sup capped_zero
  have h {y : F L} (hy : 0 ≤ y) : y ≤ dil 2 y := by
    rw [← cadd_self]
    simpa using! cadd_mono (le_refl y) hy

  refine (r.resp_mono n l hc cp (cp.dil _) (h le_sup_right) I).trans_eq ?_
  simp only [Seg.d, r.resp_dil n l hc (show (0:ℝ) < 2 by norm_num) cp, tail, mul_sub]

lemma tail_gate (hc : 0 < c) (z) {U} (hu : U ∈ D.base) {g} (rg : D.Reads l (indic U) g) :
    r.tail n l c z (r.gate n U) =
      r.ν l ⊤ * D.law l (fun x => g x * max (D.X x - z) 0) := by
  have rz := D.reads_anchor l 0
  rw [anchor_zero] at rz
  simp only [sub_eq_add_neg]
  exact r.resp_gate n l hc (((D.probe_cap l).shift _).sup capped_zero)
    (((D.probe_lives l).shift _).sup (lives_zero _))
    hu (((D.reads_X l).shift _).sup rz) rg

lemma tail_top (hc : 0 < c) (z) : r.tail n l c z ⊤ = r.premium l z := by
  simpa using! r.tail_gate n l hc z D.base.top_mem (D.reads_top l)

lemma tail_le (hc : 0 < c) (z x) :
    r.tail n l c z x ≤ r.premium l z :=
  (r.tail_mono n l hc z le_top).trans_eq (r.tail_top n l hc z)

lemma signed_le (hc : 0 < c) (z x) :
    r.P n l c x - z * r.ν l x ≤ r.tail n l c z x := by
  simpa [Seg.d] using r.tail_dominates n l hc z (Seg.mk (show ⊥ ≤ x from bot_le))

lemma exercise (hc : 0 < c) (z) :
    r.P n l c (r.strike n l z) - z * r.ν l (r.strike n l z) = r.premium l z := by
  have t := (D.reads_X l).ind_cut z
  have s := D.probe_lives l z
  have e := t.law.trans (len_ind _)
  rw [strike, r.P_gate n l hc s t, r.ν_gate n l s, ← e, mul_left_comm z,
    ← mul_sub, ← Read.mul, ← Read.sub, premium]
  congr 1
  refine Read.congr _ fun x => ?_
  split
  · rename_i h
    rw [one_mul, mul_one, max_eq_left (sub_nonneg.mpr h)]
  · rename_i h
    rw [zero_mul, mul_zero, sub_zero, max_eq_right (sub_nonpos.mpr (not_le.mp h).le)]

lemma signed_eq (hc : 0 < c) (z) {x} (hx : x ≤ r.strike n l z) :
    r.P n l c x - z * r.ν l x = r.tail n l c z x := by
  refine le_antisymm (r.signed_le n l hc z x) ?_
  have t := r.tail_dominates n l hc z (Seg.mk hx)
  simp only [Seg.d, Seg.mk_fst, Seg.mk_snd] at t
  linarith [r.tail_le n l hc z (r.strike n l z), r.exercise n l hc z]

lemma double_on (hc : 0 < c) (z) (I : Seg r.Tan) (h : I.snd ≤ r.strike n l z) :
    I.d (r.P n l c) + z * I.d (r.ν l) ≤ 2 * I.d (r.P n l (2*c)) := by
  have t := (r.tail_dominates n l hc z I).trans (r.tail_double n l hc z I)
  simp only [Seg.d] at t ⊢
  have hp : 0 < 2*c := by positivity
  rw [← r.signed_eq n l hp z h, ← r.signed_eq n l hp z (I.fst_le_snd.trans h)] at t
  linarith

lemma premium_continuous : Continuous (r.premium l) :=
  continuous_const.mul ((D.law l).continuous fun _ => (continuous_const.sub continuous_id).max
    continuous_const)

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
