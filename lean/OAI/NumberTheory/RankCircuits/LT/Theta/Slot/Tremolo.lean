module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Slot.Pulse
public import OAI.NumberTheory.RankCircuits.LT.Theta.Flute.Ade

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Duet
variable (t : Duet K L)


lemma ψ_trace {x : Ade L} {a : Ade K}
    (h : Ade.map t.i a = x + t.flip x) : Ade.ψ a = Ade.ψ x := by
  rw [Ade.ψ_rows,Ade.ψ_rows]
  congr 1
  funext r
  rw [B.ψ_def,B.ψ_def]
  exact congrArg _ (t.trace_eq (by
    rw [t.two,Finset.sum_range_succ,Finset.sum_range_one]
    have e := congrArg (fun z : Ade L => z r) h
    simpa only [Function.iterate_zero_apply,Function.iterate_one,flip, Ade.add_apply,Ade.map_apply] using e))

lemma ψ_cross (x y : Ade L) (d : Ade K) :
    Ade.ψ (d * (t.NA (x+y) - t.NA x - t.NA y)) =
      Ade.ψ (x * (Ade.map t.i d * t.flip y)) := by
  apply t.ψ_trace
  simp only [map_mul,map_sub,i_NA₂,map_add,flip_flip]
  rw [show t.flip (Ade.map t.i d) = _ from t.jobA_i d]
  ring

variable (v : Spot K r)

lemma ψ_send (x : t.J v) :
    Ade.ψ (t.send v x) = ∏ w : t.Over v, w.val.ψ (x w) := by
  rw [send_def]
  induction (Finset.univ : Finset (t.Over v)) using Finset.induction_on with
  | empty => simp
  | @insert w s h ih =>
      rw [Finset.sum_insert h, Finset.prod_insert h,
          AddChar.map_add_eq_mul,Place.ψ_send,ih]

/-- Slot pairing via additive character upstairs. -/
lemma ψ_cross_slot (x y : t.J v) :
    v.ψ (t.cross v x y) = Ade.ψ (t.send v (x * t.bar v y)) := by
  obtain ⟨y,rfl⟩ := t.ear_surj v y
  have e : t.NA (t.send v x + y) - t.NA (t.send v x) - t.NA y =
      v.place.send (t.cross v x (t.ear v y)) := by
    apply Ade.ext_place
    intro w
    by_cases hw : w = v.place
    · subst w
      rw [Place.read_send,← cross_ear,ear_send]
    · rw [Place.read_send_of_ne hw]
      change w.spot.place.read _ = _
      rw [← cross_ear, t.ear_send_ne (v':=w.spot) hw,cross_comm,cross_zero]
  have h := t.ψ_cross (t.send v x) y 1
  rw [one_mul,e, Place.ψ_send,map_one,one_mul,send_mul,← bar_ear] at h
  exact h

lemma zero_of_ψ_cross (x : t.J v) (h : ∀ y, v.ψ (t.cross v x y) = 1) : x = 0 := by
  have z : t.send v x = 0 := Ade.zero_of_ψ _ fun y => by
    have := h (t.bar v (t.ear v y))
    rw [ψ_cross_slot,bar_bar,← send_mul] at this
    exact this
  rw [← t.ear_send v x,z,map_zero]

lemma test_cross (x : t.J v) (C : ℝ)
    (h : ∀ y, ‖y‖ ≤ C → v.ψ (t.cross v x y) = 1)
    (w : t.Over v) (z : w.val.F) (hz : ‖z‖ ≤ C) :
    w.val.ψ (x w * z) = 1 := by
  let y : t.J v := Pi.single w z
  have hy : ‖y‖ ≤ C := by
    have hc := (norm_nonneg _).trans hz
    rw [pi_norm_le_iff_of_nonneg hc]
    intro a
    by_cases e : a = w
    · subst a; simpa [y]
    · simpa [y,e]
  have := h (t.bar v y) (by rwa [norm_bar])
  rw [ψ_cross_slot,bar_bar, ψ_send,Finset.prod_eq_single w] at this
  · simpa [y] using this
  · intro b _ ne
    simp [y,ne]
  · simp

lemma bounded_dual {S : Set (t.J v)} (hS : S ∈ 𝓝 0) :
    ∃ C, ∀ x, (∀ y ∈ S, v.ψ (t.cross v x y) = 1) → ‖x‖ ≤ C := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hS
  choose c hc using fun w : t.Over v =>
    w.val.bounded_dual (Metric.closedBall_mem_nhds (0 : w.val.F) hr)
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨max C 0, fun x hx => (pi_norm_le_iff_of_nonneg (le_max_right ..)).mpr ?_⟩
  intro w
  refine (hc w _ ?_).trans ((hC (Set.mem_range_self _)).trans (le_max_left ..))
  intro z hz
  exact t.test_cross v x r (fun y hy => hx y (hs (by simpa))) w z (by simpa using hz)

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
