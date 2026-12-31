module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Bank

/-!
# Scalar turns as product over teeth

Each tooth has fixed panel and uses the corresponding tag at a dial-controlled
time, with a dial-controlled nonnegative integer multiplicity, compensated
at the shutter. This form is useful for statistics and congruences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

abbrev Tooth : Option S.clock.Aux → Type
  | none => S.Leg × Fin 3
  | some _ => Bool

instance : ∀ b, Fintype (S.Tooth b)
  | none => inferInstanceAs (Fintype (S.Leg × Fin 3))
  | some _ => inferInstanceAs (Fintype Bool)

variable {S}

def Tooth.panel : {b : Option S.clock.Aux} → S.Tooth b → S.clock.Panel
  | none, i => .inl i.1
  | some i, _ => .inr i

def Tooth.jump : {b : Option S.clock.Aux} → (t : S.Tooth b) → Option S.clock.Jump
  | none, (i, 0) => some ⟨.inl i, (2 : Fin 5)⟩
  | none, (i, 1) => some ⟨.inl i, (3 : Fin 5)⟩
  | none, (_, 2) => none
  | some i, true => some ⟨.inr i, (1 : Fin 2)⟩
  | some _, false => none

variable {b : Option S.clock.Aux}

namespace Dial

variable (d : S.Dial)

def time (t : S.Tooth b) := t.jump.elim (d.extra t.panel) d.color

def mult (t : S.Tooth b) := t.jump.elim (d.power t.panel) (fun _ ↦ 1)

end Dial

lemma Dial.Sorted.le_time {p : Nat.Primes} {a : S.QuakeShape} {s}
    {d : S.Dial} (hd : d.Sorted p a s) (t : S.Tooth b) (h : d.mult t ≠ 0) :
    d.color (S.clock.onset t.panel) ≤ d.time t := by
  cases b with
  | none =>
    obtain ⟨i,(j : Fin 3)⟩ := t
    fin_cases j
    · exact hd.mid i
    · exact hd.leg i
    · exact hd.late _ h
  | some i =>
    cases t
    · exact hd.late _ h
    · exact (hd.aux i).1

variable (b) (d : S.Dial)

lemma Coil.amplitude_eq {p : Nat.Primes} (z : S.clock.Panel → (FrameC p)ˣ) (u) :
    amplitude d z b u =
      ∏ t : S.Tooth b, single (z t.panel) (d.time t) u ^ d.mult t := by
  cases b with
  | none =>
    refine Eq.trans ?_ (Fintype.prod_prod_type _).symm
    refine Finset.prod_congr rfl (fun i _ ↦ ?_)
    rw [Fin.prod_univ_three]
    rw [leg, ← pow_one (single _ _ _), ← pow_one (single _ (d.t₃ i) _)]
    rfl
  | some i =>
    refine Eq.trans ?_ (Fintype.prod_bool _).symm
    rw [amplitude,aux,← pow_one (single _ _ _)]
    rfl

namespace Dial

def rebate : Option S.clock.Aux → ℝ
  | none => (∑ i, d.t₁ i) - ∑ j, d.t₃ j
  | some i => d.a₁ i - d.a₂ i

def principal :=
  ∑ t : S.Tooth b, d.mult t * (d.time t - shutter)

lemma expense_eq :
    b.elim d.mainR d.auxR = d.principal b + d.rebate b / Fintype.card (S.Idx b) := by
  cases b with
  | none =>
    rw [Option.elim_none, mainR, principal]
    refine congrArg₂ (·+·) (Eq.trans ?_ (Fintype.sum_prod_type _).symm) ?_
    · refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [Fin.sum_univ_three, ← one_mul (d.t₂ i - shutter), ← one_mul (d.t₃ i - shutter)]
      rw [← Nat.cast_one (R := ℝ)]
      rfl
    · rw [rebate, Finset.sum_sub_distrib]

  | some i =>
    rw [Option.elim_some, auxR, principal]
    refine congrArg₂ (·+·) (Eq.trans ?_ (Fintype.sum_bool _).symm) rfl
    rw [← one_mul (d.a₂ i - shutter), ← Nat.cast_one (R:=ℝ)]
    rfl

variable (p : Nat.Primes)

/-- Integer scalar shift. -/
def swing (u : ℝ) : ℤ :=
  ∑ t : S.Tooth b, (d.mult t : ℤ) * (after p (d.time t) u - after p shutter u)


lemma totals_swing (j) :
    Totals p (fun u => d.swing b p (u+j)) (d.principal b) := by
  simp only [swing, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  refine Totals.sum (fun t ↦ ?_)
  rw [show d.time t - shutter =
    (d.time t - j + Digit.logP p) - (shutter - j + Digit.logP p) by ring]
  exact ((totals_after_add ..).sub (totals_after_add ..)).mul _

end Dial
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
