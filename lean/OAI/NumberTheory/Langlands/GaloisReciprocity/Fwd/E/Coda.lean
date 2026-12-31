module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Thin
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.MarkerAPI

/-! Making a kit from a concert. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open ProbabilityTheory Response Probability.Langlands.Cov
open scoped Topology

open scoped InnerProductSpace

open Rigidity Delivery Samples ArithmeticIntersections
open scoped ComplexConjugate

variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {s : Engine n M} {A : Type} [CompleteLattice A] [Ranked A]

namespace Engine.Panel

open Probability.Langlands

variable (h : s.Panel A)

lemma pure_minus {e : VecN n} (he : ‖e‖ = 1) :
    (s.graph .high).line 0 e = (s.bath .low).plus (-Herm.square e) :=
  s.line_zero .high he

private lemma nz {e : VecN n} (he : ‖e‖ = 1) : e ≠ 0 :=
  norm_pos_iff.mp (by rw [he]; norm_num)

def realization : Realization (s.graph .low) A where
  line := h.tone .low
  minus := h.tone .high 0
  pos := by rw [h.rank]; norm_num
  pair_line v _ hx w _ hy := by
    rw [Score.npair, h.rank, div_one, h.pair _ _ hx _ _ hy]
    rfl
  pair_minus he hf := by
    rw [Score.npair, h.rank, div_one, h.pair _ _ (nz he) _ _ (nz hf), tangent,
      pure_minus he, pure_minus hf]
  pair_mixed v _ hx _ he := by
    rw [Score.npair, h.rank, div_one, h.pair _ _ hx _ _ (nz he), tangent, pure_minus he]
  law _ _ hx := by simp [Score.nlaw, h.rank, h.law _ _ hx]
  rectangle {v} _ _ _ hxy _ a d := by
    simpa only [nrk, h.rank, div_one] using h.rectangle v hxy a d

variable [CutOK A] (q : Finset ℕ)

lemma accurate {L} (o : h.realization.Output L)
    {v : M} (hv : ‖v‖ = 1) {e : VecN n} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) :
    dist (L v e) ((h.tone .low v (r • e)).scale r + (h.tone .high 0 e).scale r)
      ≤ 2 / r := by
  apply le_of_sq_le_sq _ (by positivity)
  have := o.approx v he hr
  rw [Score.nd2, h.rank, Real.sqrt_one, div_one, hv, one_pow, mul_one, one_pow] at this
  refine le_trans (le_of_eq this) ?_
  rw [div_pow]
  exact div_le_div₀ (by norm_num) (by norm_num) (by positivity) (by linarith)

/-- Restrict to slot coordinates. -/
def table {L} (o : h.realization.Output L) (hq : ∀ i ∈ q, i < n) : TimeFrame A M q where
  E := VecN n
  eval := L
  pair := o.pair
  law := o.law
  basis i := if hi : i < n then unit ⟨i, hi⟩ else 0
  inner i j hi hj := by
    rw [dite_eq_left (hq i hi), dite_eq_left (hq j hj)]
    simp only [unit, ← EuclideanSpace.basisFun_apply]
    simpa using (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal)
      ⟨i, hq i hi⟩ ⟨j, hq j hj⟩

end Engine.Panel

namespace Keyboard

def phaseAt (i : ℕ × Bool) (b : Bool) : ℂ := (sign b : ℂ) * conj (phase i.2)

lemma norm_phaseAt (i b) : ‖phaseAt i b‖ = 1 := by
  obtain ⟨_, j⟩ := i
  cases j <;> cases b <;> simp [phaseAt, sign, phase]

lemma phaseAt_ne (i b) : phaseAt i b ≠ 0 := norm_pos_iff.mp (by rw [norm_phaseAt]; norm_num)

lemma scaled_ne (i b) {r : ℝ} (hr : 0 < r) : (r : ℂ) * phaseAt i b ≠ 0 :=
  mul_ne_zero (by exact_mod_cast hr.ne') (phaseAt_ne i b)

variable {R : Arith} [R.Full] {P : PrimePlaces R} {w : ℝ} {t : ETape P w}
variable {g : Keyboard t}

def kit (g : Keyboard t) : Kit t where
  ferry := g.ferry
  icons i b r
    | false => g.knob .low true i.1 (r * phaseAt i b)
    | true => g.knob .high false i.1 (phaseAt i b)

lemma realize [CutOK A] [Markers] (hn : 4 ≤ n) (h : s.Panel A) (hc : s.Ready)
    {q : Finset ℕ} (hq : ∀ i ∈ q, i < n) :
    ∃ F : TimeFrame A M q, ∀ ev v, ‖v‖ = 1 → g.Plays h ev v → Targets g.kit ev F v := by
  obtain ⟨L, o⟩ := Markers.exists_output (by simpa) hc h.realization
  refine ⟨h.table q o hq, ?_⟩
  intro ev v hv p i hi b r hr
  let j : Fin n := ⟨i.1, hq i.1 hi⟩
  change dist (L v (phaseAt i b • (if hi : i.1 < n then unit ⟨i.1, hi⟩ else 0)))
    ((ev (g.knob .low true j ((r : ℂ) * phaseAt i b))).scale r +
      (ev (g.knob .high false j (phaseAt i b))).scale r) ≤ 2/r
  rw [dite_eq_left (hq i.1 hi), p.knob _ _ j (scaled_ne _ _ hr), p.knob _ _ j (phaseAt_ne i b),
    mul_smul, Complex.coe_smul]
  exact h.accurate o hv (by rw [norm_smul, norm_phaseAt, norm_unit, mul_one]) hr

lemma enough (K : Packet) (q : Finset ℕ) :
    ∃ n, Enough K n ∧ ∀ i ∈ q, i < n := by
  refine ⟨K.d + q.sup id + 4, ⟨by omega, by omega⟩, fun i hi => ?_⟩
  have : i ≤ q.sup id := Finset.le_sup (f := id) hi
  omega

theorem Concert.valid [WashPair] [Peel] [Markers] {K : Packet}
    (h : g.Concert K) (hK : K.Valid) (ht : t.Valid) (hm : t.mult = 1) :
    g.kit.Valid K where
  ferry := h.ferry
  icons i b _ c hr := by
    cases c
    · exact h.knob _ _ _ (scaled_ne _ _ hr)
    · exact h.knob _ _ _ (phaseAt_ne i b)
  dry w B hw q := by
    obtain ⟨n, hn, hq⟩ := enough K q
    obtain ⟨_, a, wake, plays⟩ := h.dry hn w B hw
    obtain ⟨F, test⟩ := realize (g := g) hn.2 a (wake.ready (le_trans (by decide) hn.2)) hq
    exact ⟨F, test _ _ norm_one plays⟩
  wet w B p a d hw hp hd q := by
    obtain ⟨n, hn, hq⟩ := enough K q
    obtain ⟨_, a, plays, thin⟩ := h.wet hn w B p a d hw hp hd
    obtain ⟨F, test⟩ := realize (g := g) hn.2 a (h.ready hK ht hm hn hp hd thin) hq
    exact ⟨F, fun j => test _ _ (norm_v hK hp _) (plays j)⟩

end Keyboard

theorem coda [WashPair] [Peel] [Markers] : Coda where
  play ht hm _ hK _ h := ⟨_, h.valid hK ht hm⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
