module

public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Constraints
public import OAI.NumberTheory.Transcendence.Schanuel.Register.RoundingLaws

/-!
# Interpolation with three constraints

Maps from a middle component to two outer components impose compatibility conditions. Penalties
satisfying the submean inequality detect the pairs arising from such a configuration.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Growth Register FullRegister Microstates MovingFlags CAT
open scoped Alphabet

variable {ι : Type} [StateSpace.Facts]

/-- Three-slot setup. -/
structure Clip (M : DigitScale ι) (α β γ : Type) [Finite α] [Finite β] [Finite γ] where
  left : Slot M α
  middle : Slot M β
  right : Slot M γ
  j : Matrix α β (UltraGerm M.U ℂ)
  p : Matrix γ β (UltraGerm M.U ℂ)

namespace Clip

variable {α β γ : Type} [Finite α] [Finite β] [Finite γ]
variable {M : DigitScale ι} (C : Clip M α β γ)

structure Config (a : FullRegister M α) (b : FullRegister M β) (c : FullRegister M γ) : Prop where
  left : C.left.Fits a
  middle : C.middle.Fits b
  right : C.right.Fits c
  join : Arrow C.j b a
  view : Arrow C.p b c

@[expose] def Bracket (x : M.Micro α) (y : M.Micro γ) : Prop :=
  ∃ a b c, C.Config a b c ∧ Pairs a x ∧ Pairs c y

private abbrev W (M : DigitScale ι) (α β γ : Type) (i : ι) :=
  Cell M α i × Cell M β i × Cell M γ i

private def bill (i : ι) (w : W M α β γ i) :=
  C.left.charge i w.1 + C.middle.charge i w.2.1 + C.right.charge i w.2.2 +
  StateSpace.defect (q M.width C.j i) w.1.val w.2.1.val +
  StateSpace.defect (q M.width C.p i) w.2.2.val w.2.1.val

private def table (M : DigitScale ι) (α β γ : Type) (i : ι) : Hull (W M α β γ i) :=
  (cell M α i).prod ((cell M β i).prod (cell M γ i))

private theorem meter (i : ι) : (table M α β γ i).Meter (C.bill i) := by
  let H := table M α β γ i
  have l : H.Plot (fun w => w.1.val) := (plot_cell i).fst _
  have m : H.Plot (fun w => w.2.1.val) := ((plot_cell i).fst _).snd _
  have r : H.Plot (fun w => w.2.2.val) := ((plot_cell i).snd _).snd _
  exact ((((C.left.charge_meter l).add (C.middle.charge_meter m)).add
    (C.right.charge_meter r)).add (l.defect m _)).add (r.defect m _)

omit [StateSpace.Facts] in
private theorem five {R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {a b c d e : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    a + b + c + d + e = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have ab := add_nonneg ha hb
  have abc := add_nonneg ab hc
  rw [add_eq_zero_iff_of_nonneg (add_nonneg abc hd) he,
    add_eq_zero_iff_of_nonneg abc hd, add_eq_zero_iff_of_nonneg ab hc,
    add_eq_zero_iff_of_nonneg ha hb]
  simp only [and_assoc]

private theorem bill_iff [DigitScale.Facts] (w : ∀ i, W M α β γ i) :
    let A : SlotRaw M α := fun i => (w i).1
    let B : SlotRaw M β := fun i => (w i).2.1
    let D : SlotRaw M γ := fun i => (w i).2.2
    M.eval (fun i => C.bill i (w i)) = 0 ↔
      ∃ a b c, C.Config a b c ∧ A.Represents a ∧ B.Represents b ∧ D.Represents c := by
  intro A B D
  have ca : A.Caps 0 1 := .of_forall fun i => (w i).1.property
  have cb : B.Caps 0 1 := .of_forall fun i => (w i).2.1.property
  have cd : D.Caps 0 1 := .of_forall fun i => (w i).2.2.property
  simp only [bill, Scale.eval_add]
  change M.eval (fun i => C.left.charge i (A i)) +
    M.eval (fun i => C.middle.charge i (B i)) +
    M.eval (fun i => C.right.charge i (D i)) +
    A.defect (q _ C.j) B + D.defect (q _ C.p) B = 0 ↔ _
  rw [five, C.left.charge_iff ca, C.middle.charge_iff cb, C.right.charge_iff cd]
  · constructor
    · rintro ⟨⟨a,ha,fa⟩,⟨b,hb,fb⟩,⟨c,hc,fc⟩,aj,ap⟩
      exact ⟨a,b,c,⟨fa,fb,fc,ha.map hb (M.quasi_q ..) aj,hc.map hb (M.quasi_q ..) ap⟩,ha,hb,hc⟩
    · rintro ⟨a,b,c,h,ha,hb,hc⟩
      rw [ha.defect_eq hb (M.quasi_q ..),hc.defect_eq hb (M.quasi_q ..)]
      exact ⟨⟨a,ha,h.left⟩,⟨b,hb,h.middle⟩,⟨c,hc,h.right⟩,h.join.map.vanishes,h.view.map.vanishes⟩
  · exact M.eval_nonneg (.of_forall fun _ => C.left.charge_nonneg ..)
  · exact M.eval_nonneg (.of_forall fun _ => C.middle.charge_nonneg ..)
  · exact M.eval_nonneg (.of_forall fun _ => C.right.charge_nonneg ..)
  · exact StateFamily.defect_nonneg ..
  · exact StateFamily.defect_nonneg ..

def cost (i : ι) (x : (M.microstates i).Pad α) (y : (M.microstates i).Pad γ) : ℝ :=
  Hull.price (fun w : W M α β γ i => M.inset i w.1.val)
    (fun w => M.inset i w.2.2.val) (fun w => √(M.weight i) * C.bill i w) x.val y.val

private theorem inhabit_w (i : ι) : Nonempty (W M α β γ i) :=
  ⟨(cell_nonempty i).some,(cell_nonempty i).some,(cell_nonempty i).some⟩

theorem cost_penalty (i : ι) : Penalty (C.cost i) := by
  have := inhabit_w (M:=M) (α:=α) (β:=β) (γ:=γ) i
  have l : (table M α β γ i).Plot (fun w => w.1.val) := (plot_cell i).fst _
  have r : (table M α β γ i).Plot (fun w => w.2.2.val) := ((plot_cell i).snd _).snd _
  exact (((C.meter i).smul (Real.sqrt_nonneg (M.weight i))).penalty
    (l.comp (M.isometry_inset i) (M.wMap_inset i))
    (r.comp (M.isometry_inset i) (M.wMap_inset i))).comp
    Pad.wMap_val Pad.wMap_val Pad.isometry_val Pad.isometry_val

private theorem light (x : M.Micro α) (y : M.Micro γ) :
    (M.Negligible fun i => C.cost i (x i) (y i)) ↔
      ∃ w : ∀ i, W M α β γ i,
        M.eval (fun i => C.bill i (w i)) = 0 ∧
        (M.Negligible fun i => dist (x i).val (M.inset i (w i).1)) ∧
        (M.Negligible fun i => dist (y i).val (M.inset i (w i).2.2)) := by
  let f i w := √(M.weight i) * C.bill i w
  have meter (i) : (table M α β γ i).Meter (f i) :=
    (C.meter i).smul (by positivity)
  let a i (w : W M α β γ i) := M.inset i w.1.val
  let b i (w : W M α β γ i) := M.inset i w.2.2.val
  have nw (i) : Nonempty (W M α β γ i) := inhabit_w i
  have eqn (w : ∀ i, W M α β γ i) :
      M.eval (fun i => C.bill i (w i)) = 0 ↔ M.Negligible (fun i => f i (w i)) := by
    rw [Scale.eval_eq_zero_iff, Scale.negligible_iff]
    simp only [f, ← mul_assoc, Real.mul_self_sqrt (M.nonneg _)]
  constructor
  · intro h
    choose w hw using fun i =>
      Hull.price_approx (a i) (b i) (f i) (x i).val (y i).val one_pos
    have s := h.add (Scale.negligible_const M.weight_tendsto 1)
    have nf (i) := (meter i).nonneg (w i)
    exact ⟨w, (eqn w).mpr (s.mono nf (.of_forall fun i =>
        le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right dist_nonneg) dist_nonneg)
          (hw i).le)),
      s.bound_dist (.of_forall fun i =>
        le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (nf i)) dist_nonneg) (hw i).le),
      s.bound_dist (.of_forall fun i =>
        le_trans (le_add_of_nonneg_left (add_nonneg (nf i) dist_nonneg)) (hw i).le)⟩
  · rintro ⟨w,h,dx,dy⟩
    refine ((((eqn w).mp h).add dx).add dy).mono (fun i => (C.cost_penalty i).nonneg ..)
      (.of_forall fun i => ?_)
    exact (meter i).price_le (a := a i) (b := b i) ..

theorem cost_faint_iff [DigitScale.Facts] [RepDistance] (x : M.Micro α) (y : M.Micro γ) :
    (M.Negligible fun i => C.cost i (x i) (y i)) ↔ C.Bracket x y := by
  rw [light]
  constructor
  · rintro ⟨w,h,dx,dy⟩
    obtain ⟨a,b,c,e,ha,_,hc⟩ := (C.bill_iff w).mp h
    exact ⟨a,b,c,e,(pairs_iff ha).mpr dx,(pairs_iff hc).mpr dy⟩
  · rintro ⟨a,b,c,e,hx,hy⟩
    obtain ⟨A,ha,ca⟩ := e.left.band.exists_caps
    obtain ⟨B,hb,cb⟩ := e.middle.band.exists_caps
    obtain ⟨D,hc,cd⟩ := e.right.band.exists_caps
    let w i : W M α β γ i := (⟨_,ca i⟩,⟨_,cb i⟩,⟨_,cd i⟩)
    exact ⟨w, (C.bill_iff w).mpr ⟨a,b,c,e,ha,hb,hc⟩, hx.tracks ha, hy.tracks hc⟩

end Clip
end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
