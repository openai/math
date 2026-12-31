module

public import OAI.NumberTheory.Langlands.LocalFieldIntegers

/-!
# Witnessing a fresh residue
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open IsLocalRing

variable {K : Type} [NormedField K] [IsUltrametricDist K] {L : Type}

/-- On a finite alphabet, the observable `y` is integral and its residue
is uniform onto a subfield of size `q`. -/
def ResSlot (q : ℕ) (y : L → K) : Prop :=
  ∃ h : ∀ x, ‖y x‖ ≤ 1,
    ∃ k : Subfield (resField K), Finite k ∧ Nat.card k = q ∧
      (∀ x, residue (integers K) ⟨y x, h x⟩ ∈ k) ∧
      ∀ a b : k, Nat.card {x // residue (integers K) ⟨y x, h x⟩ = (a : resField K)} =
        Nat.card {x // residue (integers K) ⟨y x, h x⟩ = (b : resField K)}

variable {q : ℕ} {y : L → K}

lemma ResSlot.two_le (h : ResSlot q y) : 2 ≤ q := by
  obtain ⟨-, k, _, rfl, -⟩ := h
  exact Finite.one_lt_card

lemma ResSlot.norm_le (h : ResSlot q y) : ∀ x, ‖y x‖ ≤ 1 := h.choose

lemma ResSlot.viaEquiv {k : Subfield (resField K)} [Finite k] {C : Type}
    (e : L ≃ C × k) (h : ∀ x, ‖y x‖ ≤ 1)
    (hr : ∀ x, residue (integers K) ⟨y x, h x⟩ = ((e x).2 : resField K)) :
    ResSlot (Nat.card k) y := by
  refine ⟨h, k, inferInstance, rfl, fun x => ?_, fun a b => ?_⟩
  · rw [hr]
    exact (e x).2.property
  · have hc (b : k) : Nat.card {x // residue (integers K) ⟨y x, h x⟩ =
        (b : resField K)} = Nat.card C := by
      apply Nat.card_congr
      refine ⟨fun x => (e x.1).1, fun c => ⟨e.symm (c,b), by simp [hr]⟩, ?_, ?_⟩
      · rintro ⟨x, hx⟩
        ext
        change e.symm _ = x
        apply e.injective
        rw [e.apply_symm_apply]
        have hb : (e x).2 = b := Subtype.ext ((hr x).symm.trans hx)
        exact Prod.ext rfl hb.symm
      · intro c
        simp
    rw [hc, hc]

lemma ResSlot.exists_equiv [Finite L] (s : ResSlot q y) :
    ∃ k : Subfield (resField K), Finite k ∧ Nat.card k = q ∧
      ∃ C : Type, ∃ e : L ≃ C × k,
        ∀ x, residue (integers K) ⟨y x, s.norm_le x⟩ = ((e x).2 : resField K) := by
  obtain ⟨h, k, hk, hq, hi, hu⟩ := s
  let f : L → k := fun x => ⟨_, hi x⟩
  let F (a : k) := {x // f x = a}
  have hF (a : k) : Nat.card (F a) = Nat.card {x // residue (integers K) ⟨y x, h x⟩ =
        (a : resField K)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff)
  have (a : k) : Finite (F a) := inferInstance
  have he (a : k) : Nat.card (F a) = Nat.card (F 0) := by
    rw [hF,hF,hu a 0]
  let e (a : k) := (Finite.card_eq.mp (he a)).some
  refine ⟨k, hk, hq, F 0,
    (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaEquivProdOfEquiv e).trans (Equiv.prodComm ..)), ?_⟩
  intro x
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy
