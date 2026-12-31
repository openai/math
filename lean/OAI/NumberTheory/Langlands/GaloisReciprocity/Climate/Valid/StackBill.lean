module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bell
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gas
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Stack bill

Adjoin a static flag which splits along a port as a product with the
given port state. Testing a reading not seeing the spare factor omits
that factor exactly.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open EN Fwd Physics

variable {S : Static} {A B D E : Alphabet} {C : Climate S}

namespace Climate.Valid

variable (h : C.Valid) (X : Screen S)
include h

theorem pairing_split (W : Type) (y : X.Flag A)
    {p : Port B D} {x : State C.G B} {z : State C.G D}
    (sp : SplitOff p x z) (u : X.Flag (A.prod B)) :
    pairing (X.adjoin y (gas W C z)) (X.run (plug A p) u) =
      pairing (X.adjoin y (gas W C x)) u := by
  rcases sp with ⟨E,w,g,rfl,rfl⟩
  have pair (d : S.Flag (B.prod E)) :
      X.adjoin y (S.run g.port d) =
        X.run (plug A g.port) (X.adjoin y d) := by
    rw [plug, Screen.run_prod_adjoin, Rack.run_refl]
  have pl : plug A (.left B E) =
      (Port.left _ _).trans (Lab.Gate.assoc A B E).port := rfl
  rw [h.gas_push, pair, plug_trans, Rack.run_trans, Rack.pairing_run, h.gas_tens,
    ← Screen.assoc_adjoin, pl, Rack.run_trans, Rack.pairing_run,
    Screen.pairing_adjoin_left _ (h.mean_gas ..)]


variable {W : Type} [Finite W] [Nonempty W]
variable {ι : Type} [Fintype ι]

/-- Thermal reading of a group dominates sum of separate thermal
readings. Holds for either sign, using full hot/cold orthogonal frame. -/
theorem bell_sum (p : Port (GroupLab W ι) A) (t : ℝ) (y : X.Flag A) :
    ∑ i, pairing y (C.bell X ((wireCoord W i).trans p) t)
      ≤ pairing y (C.bell X p t) := by
  let q i := (wireCoord W i).trans p
  let v := X.rank * (t * t * Real.log (Nat.card W))
  classical
  have step (s : Finset ι) : ∃ b : X.Flag A, pairing b b ≤ ∑ _i ∈ s, v ∧
      ∀ u, (∑ i ∈ s, pairing (C.bell X (q i) t) u) ≤ pairing b u := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert i s hi ih =>
      obtain ⟨b, bb, ge⟩ := ih
      refine ⟨coneAdd (C.bell X (q i) t) b, ?_, fun u ↦ ?_⟩
      · have e := ge (C.bell X (q i) (-t))
        rw [Finset.sum_eq_zero] at e
        · have vv : pairing (C.bell X (q i) t) b ≤ 0 := by
            rw [pairing_comm]
            linarith only [e, h.pairing_bell_neg X (q i) t b]
          have ii : pairing (C.bell X (q i) t) (C.bell X (q i) t) = v :=
            h.pairing_bell X _ _ _
          rw [pairing_coneAdd_self, ii, Finset.sum_insert hi]
          linarith only [vv, bb]
        · intro j hj
          have ne : j ≠ i := ne_of_mem_of_not_mem hj hi
          exact h.pairing_bell_apart X ((Port.apart_coord (fun _ ↦ WordLab W) ne).post p) _ _
      · rw [Finset.sum_insert hi]
        exact (add_le_add le_rfl (ge u)).trans (pairing_coneAdd_ge ..)
  obtain ⟨b,bb,ge⟩ := step Finset.univ
  have pp : pairing (C.bell X p t) (C.bell X p t) = ∑ _ : ι, v := by
    rw [h.pairing_bell]
    change X.rank * (t * t * Real.log (Nat.card (ι → W))) = _
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ι), Nat.cast_pow, Real.log_pow, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    unfold v
    ring
  have bp : (∑ _ : ι, v) ≤ pairing b (C.bell X p t) := by
    apply le_trans _ (ge _)
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ (h.pairing_bell_trans X (wireCoord W i) p t t).symm)
  have beq : b = C.bell X p t := by
    rw [← dist_le_zero]
    suffices dist b (C.bell X p t)^2 ≤ 0 by nlinarith only [this]
    rw [dist_sq_eq, ← pairing_self, ← pairing_self]
    linarith only [bb, bp, pp]
  rw [← beq]
  simpa only [pairing_comm _ y] using ge y

end Climate.Valid

namespace Climate.Valid

variable {W : Type} [Finite W] [CommRing W]
variable {υ ι : Type} [Fintype υ] [Fintype ι]
variable (h : C.Valid) (X : Screen S) (p : Port (GroupLab W υ) A)
variable (b : Ori) (y : X.Flag A)
include h

theorem price_pair (x : State C.G (WordLab W)) (r : υ → W) :
    price C p b X y x r =
      -pairing (X.adjoin y (gas W C x)) (C.bell X (wire p b r) (pole W b)) +
      -pairing (X.adjoin y (gas W C x)) (C.bell X (wire p b r) (-pole W b)) := by
  rw [price, pivot, ← Score2.pairing_eq, bell, bell, h.opposite_pivot]
  rw [h.plain_eq]
  congr 1
  rw [← bell, h.pairing_right_plain]
  ring

theorem stackPrice_pair (x : State C.G (GroupLab W ι)) (r : ι → υ → W) :
    stackPrice C p b X y x r =
      -pairing (X.adjoin y (gas W C x)) (C.bell X (stackPort p b r) (pole W b)) +
      -pairing (X.adjoin y (gas W C x)) (C.bell X (stackPort p b r) (-pole W b)) := by
  rw [stackPrice, stack, ← Score2.pairing_eq, bell, bell, h.opposite_stack]
  rw [h.plain_eq]
  congr 1
  rw [← bell, h.pairing_right_plain]
  ring

theorem stackPrice_le {x : State C.G (GroupLab W ι)}
    {z : ι → State C.G (WordLab W)}
    (sp : ∀ i, SplitOff (wireCoord W i) (z i) x)
    (r : ι → υ → W) :
    stackPrice C p b X y x r ≤ ∑ i, price C p b X y (z i) (r i) := by
  have ge t : (∑ i, pairing (X.adjoin y (gas W C (z i))) (C.bell X (wire p b (r i)) t)) ≤
      pairing (X.adjoin y (gas W C x)) (C.bell X (stackPort p b r) t) := by
    apply le_trans _ (h.bell_sum X _ t _)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [coord_stackPort]
    conv_rhs => rw [bell_trans, h.pairing_split X W y (sp i)]
  simp_rw [h.stackPrice_pair, h.price_pair, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  exact add_le_add (neg_le_neg (ge _)) (neg_le_neg (ge _))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid
