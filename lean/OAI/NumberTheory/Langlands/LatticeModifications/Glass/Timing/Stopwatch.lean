module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Stencil

/-!
# Packet lag timing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open scoped Classical
open Chorale Filter
open scoped Topology

variable {Z : Finset ℕ} {ι : Type} [Fintype ι]

/-- Short lags to leave time to the next slot.
The speed for slot k is `beat k`; pay one beat times L for the ascent there,
with R fraction of a beat as rise margin. The final condition fits the
stepping range into the permitted final ε-time.
Two packets may use the same beat list. -/
structure Timing (p : Pkt Z ι) (α c ε : ℝ) (beat : Z → ℝ) where
  R : ℝ
  L : ℝ
  step : ℝ
  r_pos : 0 < R
  order : R ≤ L
  step_pos : 0 < step
  beat_pos k : 0 < beat k
  step_le k : step ≤ R * beat k
  shape (j) : p.v j ≤ L
  pay : R + (p.a + (Fintype.card ι + (1 : ℝ))*R) * (1 + (c/(α*p.a))*L) < L
  splice (k j) : k < j → L * beat k ≤ R * beat j
  ends k : L * beat k ≤ ε
  small : step ≤ ε

namespace Timing

variable {α c ε : ℝ} {beat : Z → ℝ} {p : Pkt Z ι}

lemma l_pos (t : Timing p α c ε beat) : 0 < t.L := t.r_pos.trans_le t.order

private lemma raw (p : Pkt Z ι) (hc : 0 < c) (ha : c < α) :
    ∀ᶠ L : ℝ in atTop, (∀ j, p.v j ≤ L) ∧
      ∀ᶠ R : ℝ in 𝓝[>] 0,
        R + (p.a + (Fintype.card ι + (1 : ℝ))*R) * (1 + (c/(α*p.a))*L) < L := by
  have hc' : 0 < 1-c/α := sub_pos.mpr ((div_lt_one (hc.trans ha)).mpr ha)
  filter_upwards [eventually_all.mpr (fun j => eventually_ge_atTop (p.v j)),
    eventually_gt_atTop (p.a/(1-c/α))] with L h1 h2
  refine ⟨h1, ?_⟩
  let f (R : ℝ) := R + (p.a + (Fintype.card ι + (1 : ℝ))*R) * (1 + (c/(α*p.a))*L)
  have hf : Continuous f := by unfold f; fun_prop
  have lt : f 0 < L := by
    rw [div_lt_iff₀ hc'] at h2
    have cp : p.a * (c / (α*p.a)) = c/α := by
      have := p.pos
      field_simp
    dsimp [f]
    rw [mul_zero, add_zero, zero_add, mul_add, ← mul_assoc, cp]
    linarith
  exact (hf.continuousWithinAt.eventually (gt_mem_nhds lt))

/-- Choose timings on the same beat list (even the same lag and step). -/
lemma pair (p q : Pkt Z ι) (hc : 0 < c) (ha : c < α) (he : 0 < ε) :
    ∃ beat, Nonempty (Timing p α c ε beat) ∧ Nonempty (Timing q α c ε beat) := by
  obtain ⟨L, hl, ⟨hp, op⟩, hq, oq⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((raw p hc ha).and (raw q hc ha))).exists
  obtain ⟨R, pay, qa, rl, r0⟩ := (op.and (oq.and
    (((eventually_lt_nhds hl).filter_mono nhdsWithin_le_nhds).and
      eventually_mem_nhdsWithin))).exists
  have hr : 0 < R := r0
  let x := L/R
  have hx : 1 < x := (one_lt_div hr).mpr rl
  have xp : 0 < x := zero_lt_one.trans hx
  have hxw := hx.le
  let last := Z.sup id
  let u := ε/L/x^last
  have hu : 0 < u := by unfold u; positivity
  have rate (k : ℕ) (hk : k ≤ last) : L*(u*x^k) ≤ ε := calc
    _ ≤ L*(u*x^last) := by gcongr
    _ = _ := by unfold u; field_simp
  let beat (k : Z) := u * x^k.val
  let t : Timing p α c ε beat :=
   { R := R, L := L, step := R*u
     r_pos := hr
     order := rl.le
     step_pos := mul_pos hr hu
     beat_pos k := mul_pos hu (pow_pos xp _)
     step_le k := mul_le_mul_of_nonneg_left
       (le_mul_of_one_le_right hu.le (one_le_pow₀ hx.le)) hr.le
     shape := hp
     pay := pay
     splice k j lt := calc
       L * _ = R * (u*x^(k.val+1)) := by
         have : R*x = L := by unfold x; field_simp
         unfold beat
         rw [pow_succ, ← this]; ring
       _ ≤ R * (u*x^j.val) := by
          have : k.val+1 ≤ j.val := lt
          gcongr
     ends k := rate k (Finset.le_sup (f := id) k.2)
     small := (mul_le_mul_of_nonneg_right rl.le hu.le).trans (by
       simpa using rate 0 (Nat.zero_le _)) }
  exact ⟨beat, ⟨t⟩, ⟨{ t with shape := hq, pay := qa }⟩⟩

end Timing

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
