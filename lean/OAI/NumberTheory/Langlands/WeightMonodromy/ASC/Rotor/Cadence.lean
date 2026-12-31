module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.Family
public import OAI.NumberTheory.Langlands.EN.Joint
import OAI.NumberTheory.Langlands.EN.WorldCost
import OAI.NumberTheory.Langlands.FlagGrade

/-! Cancelling a sensor by an opposite-temperature reference at a fresh site. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open GaloisReciprocity

open EN Passive

/-- Use a pair of unit-weight local sites. -/
abbrev clef : RefSpec Bool where
  ι := Bool
  site := .loc
  w _ := 1

theorem clef_valid (wt : Bool → ℝ) (h : ∀ i, wt i = 1) : clef.Valid wt where
  nonneg _ := zero_le_one
  le i := by
    have e : clef.fiber (.loc i) = {i} := by
      ext j
      simp [RefSpec.fiber, clef]
    rw [e, Finset.sum_singleton, h]

variable {ℓ m : ℕ}

private theorem digit_flag (n : ℕ) (D : ALab finiteKit) (h : Killed (ℓ^(n+1)) D) :
    ∃ K Q, Killed ℓ K ∧ Killed (ℓ^n) Q ∧ Nonempty (ALab.Flag K D Q) := by
  let f : D →+ D := nsmulAddMonoidHom ℓ
  refine ⟨.ofFinite f.ker, .ofFinite f.range, ?_, ?_, ?_⟩
  · intro x; exact Subtype.ext x.property
  · intro y
    apply Subtype.ext
    change ℓ^n • (y : D) = 0
    obtain ⟨x,hx⟩ := y.property
    rw [← hx]
    change ℓ^n • ℓ • x = 0
    rw [← mul_smul, ← pow_succ, h]

  · choose σ hσ using f.rangeRestrict_surjective
    exact ⟨{
      i := ⟨f.ker.subtype, trivial⟩
      p := ⟨f.rangeRestrict, trivial⟩
      σ := ⟨σ, trivial⟩
      injective := Subtype.val_injective
      exact' := fun x => by
        constructor
        · intro hx; exact ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩
        · rintro ⟨a, rfl⟩
          exact Subtype.ext a.property
      sec := hσ
    }⟩

variable (W : World finiteKit Bool)

/-- Sensor and opposing anchor. -/
def octave (q : Family (W.loc false)) (T : ℝ) (D : ALab finiteKit) :
    W.Refs clef D.lab
  | false => q D
  | true => anchor _ _ (-T)

variable [GoodWorld W]
variable {p : ℕ} {q : Family (W.loc false)} {T : ℝ}
  (ok : FamilyOK p ℓ m T q) (hw : ∀ i, W.wt i = 1)
  {D : ALab finiteKit}

include ok

omit [GoodWorld W] in
private theorem closed_octave (hd : Killed (ℓ^m) D) :
    W.ClosedRefs clef D (octave W q T D) := by
  intro i
  cases i
  · exact Em.mem_closedEm (⟨q D, ⟨_,_,ok.caps hd⟩, ok.emits hd⟩ : Em (W.loc false) D)
  · exact Em.mem_closedEm (Em.c (W.loc true) D (-T))

private theorem digit_nonneg (hd : Killed ℓ D) (x : State W.gen D.lab) :
    0 ≤ W.cost clef (octave W q T D) x := by
  rw [W.cost_def, Fintype.sum_bool]
  simp only [clef, octave, one_mul, ok.digit hd]
  rw [Solar.J_anchor_right, Solar.J_anchor_right, neg_mul, neg_add_cancel, EReal.coe_zero, sub_zero]
  exact WorldLaw.height_nonneg x

variable [EmJointTheorem]
include hw

private theorem tower_nonneg (n : ℕ) (hn : n ≤ m) (hd : Killed (ℓ^n) D)
    (x : State W.gen D.lab) :
    0 ≤ W.cost clef (octave W q T D) x := by
  induction n generalizing D with
  | zero =>
    exact digit_nonneg W ok (hd.mono (by simp)) x
  | succ n ih =>
    obtain ⟨K,Q,hk,hq,⟨f⟩⟩ := digit_flag n D hd
    have h : Killed (ℓ^m) D := hd.mono (pow_dvd_pow _ hn)
    apply le_trans _ (W.cost_grade_joint clef (clef_valid _ hw) f (closed_octave W ok h) x)
    have ef : W.refKer clef f (octave W q T D) = octave W q T K := by
      funext b
      cases b
      · exact ok.ker f h
      · exact f.ker_anchor (G := W.loc true) (-T)
    have eg : W.refQuot clef f (octave W q T D) = octave W q T Q := by
      funext b
      cases b
      · exact ok.quot f h
      · exact f.quot_anchor (G := W.loc true) (-T)
    rw [ef, eg]
    exact add_nonneg (ih (by omega) hq _) (digit_nonneg W ok hk _)

theorem minimizer_octave (hd : Killed (ℓ^m) D) :
    W.minimizer clef (octave W q T D) = 0 :=
  (IsHN.zero (tower_nonneg W ok hw m le_rfl hd) (W.cost_at_zero ..)).hn_eq

theorem thermal_octave (hd : Killed (ℓ^m) D) (t : ℝ) :
    W.cost clef (octave W q T D) (anchor W.gen D.lab t) = 0 := by
  refine le_antisymm ?_ (tower_nonneg W ok hw m le_rfl hd _)
  have h := tower_nonneg W ok hw m le_rfl hd (anchor W.gen D.lab (-t))
  rw [W.cost_anchor, neg_mul, neg_neg] at h
  rw [W.cost_anchor]
  simpa using h

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
