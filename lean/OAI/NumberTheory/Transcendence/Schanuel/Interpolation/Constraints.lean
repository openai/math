module

public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Penalty
public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Pairing
import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Disk

/-!
# Order and length constraints

Shear defects and length discrepancies measure the error in a prescribed constraint. The
resulting penalty satisfies a submean inequality.
-/

public section
noncomputable section

open OAI.Analysis

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open CAT MeasureTheory Growth

namespace Hull.Plot

variable {A : StateSpace} {X Y : Type} {W : Type*} [TopologicalSpace W]
    {H : Hull W} {a : W → A X} {b : W → A Y}

theorem defect [StateSpace.Facts] [AddCommGroup Y] (ha : H.Plot a) (hb : H.Plot b)
    (f : X → Y) :
    H.Meter (fun w => StateSpace.defect f (a w) (b w)) where
  nonneg _ := StateSpace.defect_nonneg ..
  continuous := (StateSpace.continuous_defect f).comp (ha.continuous.prodMk hb.continuous)
  convex p q t := by rw [ha.map, hb.map]; exact StateSpace.defect_chord ..
  submean u := by
    rw [← (ha.halo u).eqn, ← (hb.halo u).eqn]
    exact StateSpace.defect_wCenter ..

theorem length (ha : H.Plot a) (r : ℝ) :
    H.Meter (fun w => |A.length (a w) - r|) where
  nonneg _ := abs_nonneg _
  continuous := ((A.continuous_length.comp ha.continuous).sub continuous_const).abs
  convex p q t := by
    rw [ha.map, StateSpace.length_chord]
    have e (u v : ℝ) : (1 - t : ℝ) * u + t * v - r =
        (1 - t : ℝ) * (u - r) + t * (v - r) := by ring
    rw [e]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr t.property.2),
      abs_of_nonneg t.property.1]
  submean u := by
    rw [← (ha.halo u).eqn, StateSpace.length_wCenter]
    refine le_trans ?_ abs_integral_le_integral_abs
    rw [integral_sub _ (integrable_const _), integral_const, probReal_univ, one_smul]
    · exact le_rfl
    · exact loop_integrable (A.continuous_length.comp (ha.halo u).continuous)

end Hull.Plot

open scoped Alphabet

variable {ι : Type} [StateSpace.Facts] {M : DigitScale ι} {α : Type} [Finite α]

@[expose] section

abbrev SlotState (M : DigitScale ι) (α : Type) (i : ι) :=
  M.arena i (ComplexDigits (M.width i) α)

abbrev SlotRaw (M : DigitScale ι) (α : Type) :=
  StateFamily M.toScaledFamily fun i => ComplexDigits (M.width i) α

abbrev Cell (M : DigitScale ι) (α : Type) (i : ι) :=
  {x : SlotState M α i // StateSpace.Caps 0 1 x}

theorem cell_nonempty (i : ι) : Nonempty (Cell M α i) :=
  ⟨_, StateSpace.caps_anchor _ le_rfl zero_le_one⟩

def cell (M : DigitScale ι) (α : Type) (i : ι) : Hull (Cell M α i) where
  mix p q t := ⟨_,p.property.chord q.property t⟩
  zero _ _ := Subtype.ext (chord_zero ..)
  one _ _ := Subtype.ext (chord_one ..)
  cont := by fun_prop
  center u :=
    let v : C(Circle, SlotState M α i) := ⟨_,continuous_subtype_val.comp u.continuous⟩
    ⟨_, StateSpace.caps_wCenter v (fun _ => (u _).property)⟩

omit [Finite α] in
theorem plot_cell (i : ι) : (cell M α i).Plot Subtype.val :=
  ⟨continuous_subtype_val, fun _ _ _ => rfl,
    fun u => ⟨continuous_subtype_val.comp u.continuous,rfl⟩⟩

/-- Slot parameters. -/
structure Slot (M : DigitScale ι) (α : Type) [Finite α] where
  lo : FullRegister M α
  hi : FullRegister M α
  ref : FullRegister M α

namespace Slot

variable (S : Slot M α)

/-- Slot specification. -/
structure Fits (x : FullRegister M α) : Prop where
  band : LimitState.Band 0 1 x
  lower : S.lo ≤ x
  upper : x ≤ S.hi
  size : x.length = S.ref.length

/-- Cost for slot realization. -/
def charge (i : ι) (x : SlotState M α i) :=
  StateSpace.defect id x x + StateSpace.defect Neg.neg x x +
  StateSpace.D (S.lo.rep i) x + StateSpace.D x (S.hi.rep i) +
  |(M.arena i).length x - (M.arena i).length (S.ref.rep i)|

theorem charge_meter {W : Type*} [TopologicalSpace W] {H : Hull W} {i : ι}
    {a : W → SlotState M α i} (ha : H.Plot a) :
    H.Meter (fun w => S.charge i (a w)) :=
  ((((ha.defect ha id).add (ha.defect ha _)).add
    (ha.defect (H.plot_const _) _)).add
    ((H.plot_const _).defect ha _)).add (ha.length _)

theorem charge_nonneg (i : ι) (x : SlotState M α i) : 0 ≤ S.charge i x := by
  unfold charge StateSpace.D
  with_reducible repeat' first | apply add_nonneg | exact abs_nonneg _ | exact StateSpace.defect_nonneg ..

private theorem bill (a : SlotRaw M α) :
    M.eval (fun i => S.charge i (a i)) = 0 ↔
      ((((a.D a = 0 ∧ a.defect (fun _ => Neg.neg) a = 0) ∧ S.lo.rep.D a = 0) ∧
        a.D S.hi.rep = 0) ∧ a.length = S.ref.length) := by
  simp only [charge, Scale.eval_add, Scale.eval_abs, Scale.eval_sub]
  change a.D a + a.defect (fun _ => Neg.neg) a + S.lo.rep.D a +
    a.D S.hi.rep + |a.length - S.ref.length| = 0 ↔ _
  rw [add_eq_zero_iff_of_nonneg, add_eq_zero_iff_of_nonneg,
    add_eq_zero_iff_of_nonneg, add_eq_zero_iff_of_nonneg, abs_eq_zero, sub_eq_zero]
  all_goals with_reducible
    repeat' first | apply add_nonneg | exact abs_nonneg _ | exact StateFamily.D_nonneg .. | exact StateFamily.defect_nonneg ..

theorem charge_iff {a : SlotRaw M α} (cap : a.Caps 0 1) :
    M.eval (fun i => S.charge i (a i)) = 0 ↔ ∃ x, a.Represents x ∧ S.Fits x := by
  rw [S.bill]
  constructor
  · rintro ⟨⟨⟨⟨self,neg⟩,l⟩,u⟩,size⟩
    have live : a.Admissible := ⟨⟨_,_,cap⟩,self,neg⟩
    have h := live.represents
    exact ⟨_,h,h.band cap,(S.lo.represents.le_iff h).mpr l,(h.le_iff S.hi.represents).mpr u,
      h.length_eq.symm.trans size⟩
  · rintro ⟨x,h,f⟩
    exact ⟨⟨⟨⟨h.live.self_id,h.live.self_neg⟩,(S.lo.represents.le_iff h).mp f.lower⟩,
      (h.le_iff S.hi.represents).mp f.upper⟩,h.length_eq.trans f.size⟩

end Slot

end
end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
