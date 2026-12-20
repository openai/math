/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Seam
public import OAI.NumberTheory.RankCircuits.Echo.Proportion
public import OAI.NumberTheory.RankCircuits.Assembly.Keyhole

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Square Square.Prism ScaleSeq Por Assembly Window Igneous Collision

namespace Assembly

lemma Strip.sized (q : Strip) {ε : ℝˢ} (he : 0 < ε) :
    Sized ε 1 (q.slot ε) := by
  have x := q.amp_pos
  have y := q.s_pos
  have l := q.pos
  shadow_part ℝˢ at x
  shadow_part ℝˢ at y
  shadow_part ℝˢ at l
  rw [Sized, q.slot_a, q.slot_ell, q.slot_t he]
  trop

namespace Return

variable (e : Return)
abbrev prime : HPrime := std e.p
abbrev gapN := 2 * e.k

lemma gap_pow : e.prime.num ^ (std e.gapN) = std (Real.exp e.gap) := by
  standardize
  have p : 0 < (e.p.val : ℝ) := by exact_mod_cast e.p.property.pos
  rw [gap, logp, ← Nat.cast_ofNat, ← Nat.cast_mul,
    Real.exp_nat_mul, Real.exp_log p]

variable {e} {q r : Strip}


lemma Pair.dilates (h : e.Pair q r) {ε} (he : 0 < ε) :
    Dilates (r.slot ε) (q.slot ε) (e.prime.num ^ (std e.gapN)) := by
  rw [Dilates, Strip.slot_a, Strip.slot_a, Strip.slot_b, Strip.slot_b, q.slot_t he,
    r.slot_t he, e.gap_pow]
  standardize
  rw [Strip.s, Strip.s, h.x, h.ℓ, h.amp_eq]
  refine ⟨?_,?_,?_⟩
  · rw [← Real.exp_add]; congr 1; ring
  · rw [← Real.exp_add]; congr 1; ring
  · rw [Real.exp_neg]; field_simp

lemma Pair.bond (h : e.Pair q r) {ε} (he : 0 < ε) :
    Bond e.prime (r.slot ε) (q.slot ε) := .create (h.dilates he)

end Return

namespace Layout

variable {I E : Type} (L : Layout I E) {ε : ℝˢ}

lemma blur_ok (z) : 0 ≤ L.blur z ∧ L.blur z ≼ 1 :=
  ⟨std_strictMono.monotone (mul_nonneg (by norm_num) (L.ret.error_nn ..)),by unfold blur; trop⟩

namespace Legal

variable {L} {z : Archive} (h : L.Legal (airspace z))
include h

lemma echo_bond (he : 0 < ε) (i : I) :
    Bond L.echoPrime ((L.slot (i,true)).slot ε) ((L.slot (i,false)).slot ε) :=
  (h.pairs i).bond he


lemma echo_span [Fintype I] (ε) :
    ∃ a : ℝˢ, (0 < a ∧ a ≼ 1 ∧ 1 ≼ a) ∧ ∀ i : I,
      a ≤ ((L.slot (i,true)).slot ε).a ∧
      ((L.slot (i,true)).slot ε).b < a * L.echoPrime.num := by
  obtain ⟨x,k⟩ := h.line
  have p := Real.exp_pos (x - L.ret.gap)
  shadow_part ℝˢ at p
  refine ⟨std (Real.exp (x-L.ret.gap)), by trop, fun i => ?_⟩
  rw [Strip.slot_a,Strip.slot_b,echoPrime]
  standardize
  rw [Strip.s,(h.pairs i).x,(h.pairs i).ℓ]
  refine ⟨Real.exp_monotone (sub_le_sub_right (k i).1 _),?_⟩
  have e : (L.ret.p.val : ℝ) = Real.exp (logp L.ret.p) :=
    (Real.exp_log (by exact_mod_cast L.ret.p.property.pos)).symm
  rw [e,← Real.exp_add,Real.exp_lt_exp]
  linarith only [(k i).2]

variable [PlaceAPI]

lemma echo_coat : z.torque.coat L.echoPrime = .canon := clean_coat h.prime
lemma echo_not₀ : L.echoPrime ≠ z.torque.p₀ := clean_not₀ h.prime

end Legal
end Layout
end Assembly


namespace Collision.Compass

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)
include R

lemma snapshot (p : Nat.Primes) : Photo z.main (QS 30000) (std p) ε ξ :=
  ⟨by trop, std_has _ _, Archive.numStd _, by trop [R.arc,R.tangent]⟩

lemma echo_photo {I E : Type} (L : Layout I E) :
    Photo z.main (QS 30000) L.echoPrime ε ξ := R.snapshot _

end Collision.Compass
end OAI.NumberTheory.RankCircuits
