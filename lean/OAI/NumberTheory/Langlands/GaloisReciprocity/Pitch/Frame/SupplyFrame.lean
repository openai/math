module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Volley
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Balance

/-! Cofinite prime supply for auxiliary volleys. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Analysis.Langlands

open Filter

lemma Frame.supply_cofinite {I : Type} {U : UFrame I} (s : Frame U)
    [PrimeBalance] (d : Side) {S : Set Nat.Primes} (h : S ∈ cofinite) :
    s.Supply d (fun _ p => p ∈ S) := by
  obtain ⟨m,hm⟩ := PrimeBalance.supply S h
  have : ∀ᶠ i in U.f, ∃ A : Finset Nat.Primes,
      (∀ p ∈ A, (s i).Range d p ∧ p ∈ S) ∧ (s i).P d ≤ (s i).M ^ 76 * A.card := by
    obtain ⟨n,hn⟩ := exists_nat_gt m
    have g := (huge_iff.mp s.huge n).le
    ultra at g
    filter_upwards [g] with i hi
    have u := hm (s i) (hn.le.trans hi) ((s i).P d)
      (by unfold Scale.P; split <;> simp)
    obtain ⟨T,ht,c⟩ := u
    exact ⟨T,fun p hp => (ht p hp).symm, (mul_comm ..).ge.trans' c⟩
  obtain ⟨A,g⟩ := U.eventually_exists.mp this
  refine ⟨A,g.mono (fun _ h => h.1), fun i => (s i).M ^ 76, ?_, g.mono fun _ h => h.2⟩
  have u : U.cls (fun i => (s i).M ^ 76) = s.M ^ 76 := by
    unfold Frame.M
    ultra with i
    rfl
  rw [u]
  exact moderate_self.pow _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
