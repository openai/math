module

public import OAI.NumberTheory.Langlands.BlochKato.Family.Works
public import OAI.NumberTheory.Langlands.EN.EmitterHeat
public import OAI.NumberTheory.Langlands.LabelFinite
import OAI.NumberTheory.Langlands.BlochKato.Family.Winner
import OAI.NumberTheory.Langlands.BlochKato.Family.WorksBasic
import OAI.NumberTheory.Langlands.BlochKato.JointGrade
import OAI.NumberTheory.Langlands.EN.Tables
import OAI.NumberTheory.Langlands.FlagGrade
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Sign tests for reference families

Paper 9 SW R3, prefix coercivity via testing positive and negative
emitters separately (even with passive factors). We use exact grading of
emitters, and the homogeneous optimization criterion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open Lab EN _root_.Filter

variable {G : Geo finiteKit} {A B L Q : ALab finiteKit}

namespace EN.Em
section
variable {K : LabelKit} {G : Geo K} [EmCore G] {A B : ALab K}

private theorem lattice_pair (x y : Em G A) (u v : Em G B) :
    x.pair u ⊔ y.pair v = (x ⊔ y).pair (u ⊔ v) ∧
    x.pair u ⊓ y.pair v = (x ⊓ y).pair (u ⊓ v) := by
  have hs : x.pair u ⊔ y.pair v = (x ⊔ y).pair (u ⊔ v) := by
    apply eq_of_forall_ge_iff
    intro z
    rw [le_def, le_def]
    unfold Emits
    simp only [emit_sup, emit_pair_iff]
    exact and_and_and_comm
  refine ⟨hs, Eq.symm ?_⟩
  apply eq_of_le_of_rk_ge
  · exact le_inf (pair_mono inf_le_left inf_le_left) (pair_mono inf_le_right inf_le_right)
  · have h := rk_sup_add_rk_inf (x.pair u) (y.pair v)
    rw [hs, rk_pair, rk_pair, rk_pair] at h
    rw [rk_pair]
    linarith only [h, rk_sup_add_rk_inf x y, rk_sup_add_rk_inf u v]

theorem pairing_nonpos_of_signs {x y : Em G A} (hx : x ≤ 0) (hy : 0 ≤ y) :
    pairing x.state y.state ≤ 0 := by
  have h := sort_dist x 0 y 0
  rw [inf_eq_left.mpr hx, inf_eq_right.mpr hy, sup_eq_right.mpr hx, sup_eq_left.mpr hy,
    dist_comm 0 y, dist_self, zero_pow (by decide), add_zero] at h
  simp only [← dist_state, state_zero] at h
  rw [dist_sq_eq x.state y.state] at h
  linarith only [h]

end
end EN.Em

namespace BlochKato

lemma finite_control (G : Geo finiteKit) : Control G :=
  control_finiteKit G

attribute [local instance] finite_control

abbrev Test.Choir (T : Test G) (A : ALab finiteKit) :=
  ∀ i, Em (T.H i) A

variable {T : Test G}

abbrev Test.Choir.refs (z : T.Choir A) : T.Refs A.lab :=
  fun i => (z i).state

namespace Family

/-- Positive (true) or negative (false) emitter test. -/
def Signed (f : Family G) (T : Test G) (c : ℝ) (p : Bool) (A : ALab finiteKit)
    (z : T.Choir A) : Prop :=
  ∀ x : Em G A, (if p then 0 ≤ x else x ≤ 0) → x.state ∈ (f A.lab).dom →
    f.aug T z.refs x.state ≤ c * lon x.state

variable [EmHeatTheorem] [IsCone G] [Split G] [∀ i, Split (T.H i)]
  {f : Family G} (h : f.Works T) {c : ℝ} {p : Bool}

namespace Works
include h

omit [EmHeatTheorem] [Split G] [∀ i, Split (T.H i)] in
private theorem winner (z : T.Choir L) {e} (he : f.Eligible A L e) (c : ℝ) :
    ∃ x : Em G A, f.Winner T e z.refs c x.state := by
  obtain ⟨x,hx⟩ := h.exists_winner he z.refs c
  have cap := h.winner_capped he hx (fun i => (z i).capped)
  have em := h.winner_emits he hx hx (fun i => (z i).emits)
  exact ⟨⟨x,cap,em⟩,hx⟩

omit [∀ i, Split (T.H i)] in
theorem signed_caps (z : T.Choir A) (s : T.ι → ℝ)
    (hs : ∀ i, if p then z i ≤ Em.c _ _ (s i) else Em.c _ _ (s i) ≤ z i)
    (hb : if p then (∑ i, T.w i * s i) ≤ c else c ≤ ∑ i, T.w i * s i) :
    f.Signed T c p A z := by
  intro x hx hx'
  obtain ⟨y,hy⟩ := h.winner z (h.eligible_id A) c
  refine sub_nonpos.mp ((hy.bound hx').trans ?_)
  cases p
  · rw [pairing_comm]
    have e : Em.c G A _ ≤ y :=
      h.winner_low (h.eligible_id A) hy s hs
    refine Em.pairing_nonpos_of_signs hx (le_trans ?_ e)
    rw [← Em.c_zero]
    exact Em.c_le_c G A (sub_nonneg.mpr hb)
  · have e : y ≤ Em.c G A _ :=
      h.winner_high (h.eligible_id A) hy s hs
    refine Em.pairing_nonpos_of_signs (e.trans ?_) hx
    rw [← Em.c_zero]
    exact Em.c_le_c G A (sub_nonpos.mpr hb)

private theorem joint (l : ALab.Flag A L Q) (z : T.Choir L)
    (x : Em G L) (hx : x.state ∈ (f L.lab).dom) :
    (x.quot l).state ∈ (f Q.lab).dom ∧
    (x.ker l).state ∈ (f A.lab).dom ∧
    f.aug T z.refs x.state ≤
      f.aug T (fun i => ((z i).quot l).state) (x.quot l).state +
      f.aug T (fun i => ((z i).ker l).state) (x.ker l).state := by
  rw [← h.aug_push l.coord z.refs hx]
  refine h.aug_grade _ _ _ ?_ ((h.law.push_mem l.coord _).mpr hx)
  intro i _
  obtain ⟨a,b,hb⟩ := (z i).capped
  filter_upwards [eventually_ge_atTop (b-a)] with s hs
  simpa only [l.push_coord_heat] using! Em.heat_split l hb hs

theorem signed_of_flag (l : ALab.Flag A L Q) (z : T.Choir L)
    (hQ : f.Signed T c p Q (fun i => (z i).quot l))
    (hA : f.Signed T c p A (fun i => (z i).ker l)) :
    f.Signed T c p L z := by
  intro x hx hx'
  obtain ⟨hq, ha, k⟩ := h.joint l z x hx'
  rw [← x.lon_quot_add_ker l, mul_add]
  rw [← Em.c_zero] at hx
  refine k.trans (add_le_add (hQ _ ?_ hq) (hA _ ?_ ha))
  · rw [← Em.c_zero, ← Em.quot_c (G := G) l]
    cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢ <;> exact Em.quot_mono l hx
  · rw [← Em.c_zero, ← Em.ker_c (G := G) l]
    cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢ <;> exact Em.ker_mono l hx


private theorem signed_sort (z : T.Choir A) (x : Em G A) (hx : x.state ∈ (f A.lab).dom) :
    (x ⊓ 0).state ∈ (f A.lab).dom ∧
    (x ⊔ 0).state ∈ (f A.lab).dom ∧
    f.aug T z.refs x.state ≤ f.aug T z.refs (x ⊓ 0).state + f.aug T z.refs (x ⊔ 0).state := by
  let y : Em G A := 0
  have hy : y.state ∈ (f A.lab).dom := h.law.zero_mem _
  obtain ⟨ha,hb,k⟩ := h.joint (.diff A) (fun i => (z i).pair (z i)) (x.pair y)
    ((h.adds.dom ..).mpr ⟨hx,hy⟩)
  simp only [Em.ker_diff, Em.quot_diff, inf_idem, sup_idem] at k
  refine ⟨ha,hb, le_trans ?_ k⟩
  change _ ≤ f.aug T (T.tens z.refs z.refs) (x.state ⊗ₑ y.state)
  rw [h.aug_tens _ _ hx hy, show y.state = 0 from rfl, h.aug_zero, add_zero]

/-- The two sign tests on the active register suffice, after grading
references once in each of the two orders. -/
theorem passive (z : T.Choir (A.prod B))
    (hpos : f.Signed T c true A (fun i => (z i).quot (.split A B)))
    (hneg : f.Signed T c false A (fun i => (z i).ker (.right A B)))
    (u : State G A.lab) (hu : u ⊗ₑ 0 ∈ (f (A.prod B).lab).dom) :
    f.aug T z.refs (u ⊗ₑ 0) ≤ c * lon u := by
  obtain ⟨x,hx⟩ := h.winner z (h.eligible_pad A B) c
  suffices hzero : x.state = 0 by
    exact sub_nonpos.mp ((hx.bound hu).trans (by rw [hzero, zero_pairing]))
  obtain ⟨ha,hb,k⟩ := h.signed_sort z (x.pair 0) hx.mem
  have ⟨eq₁,eq₂⟩ := @Em.lattice_pair _ G _ A B x 0 0 0
  rw [sup_idem, Em.pair_zero] at eq₁
  rw [inf_idem, Em.pair_zero] at eq₂
  rw [eq₁] at hb k
  rw [eq₂] at ha k
  have lonx : lon x.state = lon (x ⊓ 0).state + lon (x ⊔ 0).state := by
    simp only [← Em.rk_eq]
    rw [add_comm, rk_sup_add_rk_inf, Em.rk_zero, add_zero]
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [← hx.eq, sub_nonpos, lonx, mul_add]
  refine k.trans (add_le_add ?_ ?_)
  · let l := ALab.Flag.right A B
    obtain ⟨eq₃,eq₄⟩ := Em.quot_ker_of_push l ((x ⊓ 0).pair 0) 0 (x ⊓ 0)
      (by rw [ALab.Flag.right_coord, Em.state_pair, push_swap])
    obtain ⟨_,hm,w⟩ := h.joint l z _ ha
    rw [eq₄] at hm w
    rw [eq₃, Em.state_zero, h.aug_zero, zero_add] at w
    exact w.trans (hneg _ inf_le_right hm)
  · let l := ALab.Flag.split A B
    obtain ⟨eq₃,eq₄⟩ := Em.quot_ker_of_push l ((x ⊔ 0).pair 0) (x ⊔ 0) 0
      (by rw [ALab.Flag.split_coord, Em.state_pair, push_refl])
    obtain ⟨hm,_,w⟩ := h.joint l z _ hb
    rw [eq₃] at hm w
    rw [eq₄, Em.state_zero, h.aug_zero, add_zero] at w
    exact w.trans (hpos _ le_sup_right hm)

end Works
end Family
end BlochKato
end OAI.NumberTheory.Langlands
