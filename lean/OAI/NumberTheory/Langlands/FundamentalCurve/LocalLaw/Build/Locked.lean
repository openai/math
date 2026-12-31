module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Rendering

/-!
# Deterministic displacements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build


variable {L : Type} [Lattice L] [Ranked L] [Window L]
  {o : L} {F : Clip L} {a : ℝ}

/-- Operator with deterministic fee curve. -/
def Locked (o : L) (F : Clip L) (a : ℝ) := ∀ c, F.fee o c = min c a

theorem Locked.mk (hit : F.pay o a = 0) (hi : ∀ c, a ≤ c → F.fee o c ≤ a) :
    Locked o F a := by
  intro c
  rcases le_total c a with l | h
  · have k := le_antisymm ((F.pay_mono _ l).trans_eq hit) (F.pay_nonneg ..)
    rw [F.pay_eq] at k
    exact (sub_eq_zero.mp k).symm.trans (min_eq_left l).symm
  rw [min_eq_right h]
  rw [F.pay_eq] at hit
  exact le_antisymm (hi c h) ((sub_eq_zero.mp hit).trans_le (F.fee_mono _ h))

theorem locked_iff (s : F.Stationary) :
    Locked o F a ↔ Costs F a ∧ F.TightAt o a := by
  constructor
  · intro l
    have g c (h : a ≤ c) := (l c).trans (min_eq_right h)
    exact ⟨.of_tail s g,fun _ h => (g _ h).trans (g a le_rfl).symm⟩
  rintro ⟨h,k⟩
  exact .mk (by rw [F.pay_eq,h.fee_of k,sub_self]) (fun _ _ => h.le ..)

theorem Locked.pay (l : Locked o F a) : F.pay o a = 0 := by
  rw [F.pay_eq,l a,min_self,sub_self]

theorem Reads.locked {X : Type} [TopologicalSpace X] {m : Mean X} {C : Chart o m} {f : X → ℝ}
    (r : Reads C F f) (l : Locked o F a) (x) : f x = a :=
  let h := (locked_iff r.tight.models.toStationary).mp l
  r.eq_of_tight h.1 h.2 x

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
