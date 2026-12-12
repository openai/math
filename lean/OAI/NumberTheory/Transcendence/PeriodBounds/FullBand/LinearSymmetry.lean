module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Transfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Complex

/-!
# Linear symmetry on complex wires

Transfer API. Following *Arithmetic estimates* and *p-adic Schanuel*; patterned on `StateSpace.Laws` (modified);

Like `FullBand.act`, `label` and `wire` use invertibility assumptions
`∀ᶠ i in B.U, IsUnit (g i)`. Under this assumption, the action
depends only on ultrafilter-eventual values. In fact it suffices that
the action on some representative agrees eventually.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology LimitStates Matrix
open scoped Alphabet

variable [Digit] {α : Type} {B : Batch α} {t : Therm}
variable {I : Type} [Fintype I] [DecidableEq I]
variable {g h : α → Matrix I I ℂ}
variable [FullBand.Core] [B.VanishingBatch] [StateSpace.ComplexFacts]

omit [FullBand.Core] in
lemma BandFamily.wire_eq_label (x : ComplexBandFamily B t I) (g : α → Matrix I I ℂ) :
    x.wire g = x.label (fun i => (g i)⁻¹.transpose) :=
  funext fun _ => StateSpace.wire_eq_label _ _

lemma FullBand.wire_eq_label (a : ComplexBand B t I) (g : α → Matrix I I ℂ) :
    a.wire g = a.label (fun i => (g i)⁻¹.transpose) := by
  rw [wire, BandFamily.wire_eq_label, label]

omit [B.VanishingBatch] [StateSpace.ComplexFacts] [Fintype I] [DecidableEq I] in
lemma FullBand.label_eq_act {I : Type} [Finite I]
    (a : ComplexBand B t I) (g : α → Matrix I I ℂ) :
    a.label g = a.act (fun i => realify (g i)) := rfl

section
omit [FullBand.Core] [B.VanishingBatch]

private lemma unit_realify (hg : ∀ᶠ i in B.U, IsUnit (g i)) :
    ∀ᶠ i in B.U, IsUnit ((fun i => realify (g i)) i) := by
  simp only [Matrix.isUnit_iff_isUnit_det, StateSpace.det_realify, isUnit_iff_ne_zero,
    ne_eq, sq_eq_zero_iff, norm_eq_zero] at *
  exact hg

omit [StateSpace.ComplexFacts]
private lemma unit_inv (hg : ∀ᶠ i in B.U, IsUnit (g i)) :
    ∀ᶠ i in B.U, IsUnit (g⁻¹ i) := by
  simpa [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv, Ring.inverse_eq_inv] using hg

private lemma unit_contra (hg : ∀ᶠ i in B.U, IsUnit (g i)) :
    ∀ᶠ i in B.U, IsUnit ((fun i => (g i)⁻¹.transpose) i) := by
  simpa [Matrix.isUnit_iff_isUnit_det] using unit_inv hg

omit [Digit] in
private lemma det_ok {F : Type} [Field F] {m : Matrix I I F} (h : IsUnit m) : m.det ≠ 0 :=
  ((isUnit_iff_isUnit_det _).mp h).ne_zero

end

lemma BandFamily.Shows.label {x : ComplexBandFamily B t I} {a} (hx : x.Shows a) (hg : ∀ᶠ i in B.U, IsUnit (g i)) :
    (x.label g).Shows (a.label g) :=
  hx.act (unit_realify hg)

lemma BandFamily.Shows.wire {x : ComplexBandFamily B t I} {a} (hx : x.Shows a) (hg : ∀ᶠ i in B.U, IsUnit (g i)) :
    (x.wire g).Shows (a.wire g) := by
  rw [BandFamily.wire_eq_label, FullBand.wire_eq_label]
  exact hx.label (unit_contra hg)

namespace FullBand

section

lemma label_one (a : ComplexBand B t I) : a.label 1 = a :=
  (a.shows.label (Eventually.of_forall fun _ => isUnit_one)).eq_of_eventuallyEq a.shows
    (Eventually.of_forall fun _ => StateSpace.label_one _)

variable (hg : ∀ᶠ i in B.U, IsUnit (g i))
include hg

lemma label_mul (hh : ∀ᶠ i in B.U, IsUnit (h i)) (a : ComplexBand B t I) :
    a.label (g * h) = (a.label h).label g := by
  have u : ∀ᶠ i in B.U, IsUnit ((g * h) i) := (hg.and hh).mono fun _ z => z.1.mul z.2
  exact (a.shows.label u).eq_of_eventuallyEq ((a.shows.label hh).label hg)
    ((hg.and hh).mono fun _ z => StateSpace.label_mul (det_ok z.1) (det_ok z.2) _)

lemma label_congr (eq : h =ᶠ[B.U] g) (a : ComplexBand B t I) : a.label h = a.label g :=
  ((a.shows.label hg).of_eventuallyEq (y := a.rep.label h)
    (eq.mono fun _ he => by simp [BandFamily.label, he])).eq

lemma label_inv_cancel (a : ComplexBand B t I) : (a.label g⁻¹).label g = a := by
  rw [← label_mul hg (unit_inv hg)]
  refine (label_congr (g := 1) (Eventually.of_forall fun _ => isUnit_one) ?_ a).trans (label_one a)
  exact hg.mono fun i hu => mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)

lemma inv_label_cancel (a : ComplexBand B t I) : (a.label g).label g⁻¹ = a := by
  rw [← label_mul (unit_inv hg) hg]
  refine (label_congr (g := 1) (Eventually.of_forall fun _ => isUnit_one) ?_ a).trans (label_one a)
  exact hg.mono fun i hu => nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu)

lemma Dshift_label (a b : ComplexBand B t I) {s} (hs : 0 ≤ s) :
    (a.label g).Dshift s (b.label g) = a.Dshift s b :=
  Dshift_act (unit_realify hg) _ _ hs

lemma D_label (a b : ComplexBand B t I) : (a.label g).D (b.label g) = a.D b :=
  Dshift_label hg a b le_rfl

lemma sq_label (a b : ComplexBand B t I) : (a.label g).sq (b.label g) = a.sq b :=
  sq_act (unit_realify hg) _ _

lemma label_le_label {a b : ComplexBand B t I} : a.label g ≤ b.label g ↔ a ≤ b := by
  rw [le_iff, D_label hg, le_iff]

def labelIso : ComplexBand B t I ≃o ComplexBand B t I where
  toFun := label g
  invFun := label (g⁻¹)
  left_inv := inv_label_cancel hg
  right_inv := label_inv_cancel hg
  map_rel_iff' := label_le_label hg

lemma label_injective : Function.Injective (label g : ComplexBand B t I → _) :=
  (labelIso hg).injective

lemma label_inf (a b : ComplexBand B t I) : (a ⊓ b).label g = a.label g ⊓ b.label g :=
  (labelIso hg).map_inf a b

lemma label_sup (a b : ComplexBand B t I) : (a ⊔ b).label g = a.label g ⊔ b.label g :=
  (labelIso hg).map_sup a b

end

section

lemma wire_one (a : ComplexBand B t I) : a.wire 1 = a :=
  (a.shows.wire (Eventually.of_forall fun _ => isUnit_one)).eq_of_eventuallyEq a.shows
    (Eventually.of_forall fun _ => StateSpace.wire_one _)

variable (hg : ∀ᶠ i in B.U, IsUnit (g i))
include hg

lemma wire_mul (hh : ∀ᶠ i in B.U, IsUnit (h i)) (a : ComplexBand B t I) :
    a.wire (g * h) = (a.wire h).wire g := by
  have u : ∀ᶠ i in B.U, IsUnit ((g * h) i) := (hg.and hh).mono fun _ z => z.1.mul z.2
  exact (a.shows.wire u).eq_of_eventuallyEq ((a.shows.wire hh).wire hg)
    ((hg.and hh).mono fun _ z => StateSpace.wire_mul (det_ok z.1) (det_ok z.2) _)

lemma wire_congr (eq : h =ᶠ[B.U] g) (a : ComplexBand B t I) : a.wire h = a.wire g :=
  ((a.shows.wire hg).of_eventuallyEq (y := a.rep.wire h)
    (eq.mono fun _ he => by simp [BandFamily.wire, he])).eq

lemma wire_inv_cancel (a : ComplexBand B t I) : (a.wire g⁻¹).wire g = a := by
  rw [← wire_mul hg (unit_inv hg)]
  refine (wire_congr (g := 1) (Eventually.of_forall fun _ => isUnit_one) ?_ a).trans (wire_one a)
  exact hg.mono fun i hu => mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)

lemma inv_wire_cancel (a : ComplexBand B t I) : (a.wire g).wire g⁻¹ = a := by
  rw [← wire_mul (unit_inv hg) hg]
  refine (wire_congr (g := 1) (Eventually.of_forall fun _ => isUnit_one) ?_ a).trans (wire_one a)
  exact hg.mono fun i hu => nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu)

lemma Dshift_wire (a b : ComplexBand B t I) {s} (hs : 0 ≤ s) :
    (a.wire g).Dshift s (b.wire g) = a.Dshift s b := by
  rw [wire_eq_label, wire_eq_label, Dshift_label (unit_contra hg) _ _ hs]

lemma D_wire (a b : ComplexBand B t I) : (a.wire g).D (b.wire g) = a.D b :=
  Dshift_wire hg a b le_rfl

lemma sq_wire (a b : ComplexBand B t I) : (a.wire g).sq (b.wire g) = a.sq b := by
  rw [wire_eq_label, wire_eq_label, sq_label (unit_contra hg)]

lemma wire_le_wire {a b : ComplexBand B t I} : a.wire g ≤ b.wire g ↔ a ≤ b := by
  rw [le_iff, D_wire hg, le_iff]

def wireIso : ComplexBand B t I ≃o ComplexBand B t I where
  toFun := wire g
  invFun := wire (g⁻¹)
  left_inv := inv_wire_cancel hg
  right_inv := wire_inv_cancel hg
  map_rel_iff' := wire_le_wire hg

lemma wire_injective : Function.Injective (wire g : ComplexBand B t I → _) :=
  (wireIso hg).injective

lemma wire_inf (a b : ComplexBand B t I) : (a ⊓ b).wire g = a.wire g ⊓ b.wire g :=
  (wireIso hg).map_inf a b

lemma wire_sup (a b : ComplexBand B t I) : (a ⊔ b).wire g = a.wire g ⊔ b.wire g :=
  (wireIso hg).map_sup a b

end

lemma length_label (hg : ∀ᶠ i in B.U, IsUnit (g i)) (a : ComplexBand B t I) :
    (a.label g).length = a.length - B.eval fun i => 2 * t.width * Real.log ‖(g i).det‖ := by
  rw [label_eq_act, length_act (unit_realify hg)]
  congr 1
  apply B.eval_congr
  exact Eventually.of_forall fun _ => by
    rw [StateSpace.det_realify, Real.log_pow]; push_cast; ring

lemma length_wire (hg : ∀ᶠ i in B.U, IsUnit (g i)) (a : ComplexBand B t I) :
    (a.wire g).length = a.length + B.eval fun i => 2 * t.width * Real.log ‖(g i).det‖ := by
  rw [wire_eq_label, length_label (unit_contra hg),
    sub_eq_add_neg, ← B.eval_neg]
  simp [det_nonsing_inv, Ring.inverse_eq_inv]

variable {J : Type} [Fintype J] [DecidableEq J]

lemma label_creindex (hg : ∀ᶠ i in B.U, IsUnit (g i)) (e : I ≃ J) (a : ComplexBand B t I) :
    (a.creindex e).label (fun i => Matrix.reindex e e (g i)) = (a.label g).creindex e := by
  have eu : ∀ᶠ i in B.U, IsUnit ((fun i => Matrix.reindex e e (g i)) i) := by
    simpa [isUnit_iff_isUnit_det] using hg
  exact ((a.shows.creindex e).label eu).eq_of_eventuallyEq ((a.shows.label hg).creindex e)
    (hg.mono fun _ h => StateSpace.label_creindex (det_ok h) _ _)

lemma label_ctensor {h : α → Matrix J J ℂ}
    (hg : ∀ᶠ i in B.U, IsUnit (g i)) (hh : ∀ᶠ i in B.U, IsUnit (h i))
    (a : ComplexBand B t I) (b : ComplexBand B t J) :
    (a.ctensor b).label (fun i => Matrix.fromBlocks (g i) 0 0 (h i)) =
      (a.label g).ctensor (b.label h) := by
  have eu : ∀ᶠ i in B.U, IsUnit ((fun i => Matrix.fromBlocks (g i) 0 0 (h i)) i) := by
    simpa [isUnit_iff_isUnit_det] using hg.and hh
  exact ((a.shows.ctensor b.shows).label eu).eq_of_eventuallyEq
    ((a.shows.label hg).ctensor (b.shows.label hh))
    ((hg.and hh).mono fun _ p => StateSpace.label_ctensor (det_ok p.1) (det_ok p.2) _ _)

lemma wire_creindex (hg : ∀ᶠ i in B.U, IsUnit (g i)) (e : I ≃ J) (a : ComplexBand B t I) :
    (a.creindex e).wire (fun i => Matrix.reindex e e (g i)) = (a.wire g).creindex e := by
  have eu : ∀ᶠ i in B.U, IsUnit ((fun i => Matrix.reindex e e (g i)) i) := by
    simpa [isUnit_iff_isUnit_det] using hg
  exact ((a.shows.creindex e).wire eu).eq_of_eventuallyEq ((a.shows.wire hg).creindex e)
    (hg.mono fun _ h => StateSpace.wire_creindex (det_ok h) _ _)

lemma wire_ctensor {h : α → Matrix J J ℂ}
    (hg : ∀ᶠ i in B.U, IsUnit (g i)) (hh : ∀ᶠ i in B.U, IsUnit (h i))
    (a : ComplexBand B t I) (b : ComplexBand B t J) :
    (a.ctensor b).wire (fun i => Matrix.fromBlocks (g i) 0 0 (h i)) =
      (a.wire g).ctensor (b.wire h) := by
  have eu : ∀ᶠ i in B.U, IsUnit ((fun i => Matrix.fromBlocks (g i) 0 0 (h i)) i) := by
    simpa [isUnit_iff_isUnit_det] using hg.and hh
  exact ((a.shows.ctensor b.shows).wire eu).eq_of_eventuallyEq
    ((a.shows.wire hg).ctensor (b.shows.wire hh))
    ((hg.and hh).mono fun _ p => StateSpace.wire_ctensor (det_ok p.1) (det_ok p.2) _ _)

section
omit [StateSpace.ComplexFacts]
variable [StateSpace.ActBlockLaw] {m : α → Matrix I I ℝ}

lemma act_reindex (hg : ∀ᶠ i in B.U, IsUnit (m i)) (e : I ≃ J) (a : FullBand B t I) :
    (a.reindex e).act (fun i => Matrix.reindex e e (m i)) = (a.act m).reindex e := by
  have eu : ∀ᶠ i in B.U, IsUnit ((fun i => Matrix.reindex e e (m i)) i) := by
    simpa [isUnit_iff_isUnit_det] using hg
  exact ((a.shows.reindex e).act eu).eq_of_eventuallyEq ((a.shows.act hg).reindex e)
    (hg.mono fun _ h => StateSpace.act_reindex (det_ok h) _ _)

lemma act_tensor {h : α → Matrix J J ℝ}
    (hg : ∀ᶠ i in B.U, IsUnit (m i)) (hh : ∀ᶠ i in B.U, IsUnit (h i))
    (a : FullBand B t I) (b : FullBand B t J) :
    (a.tensor b).act (fun i => Matrix.fromBlocks (m i) 0 0 (h i)) =
      (a.act m).tensor (b.act h) := by
  have eu : ∀ᶠ i in B.U, IsUnit ((fun i => Matrix.fromBlocks (m i) 0 0 (h i)) i) := by
    simpa [isUnit_iff_isUnit_det] using hg.and hh
  exact ((a.shows.tensor b.shows).act eu).eq_of_eventuallyEq
    ((a.shows.act hg).tensor (b.shows.act hh))
    ((hg.and hh).mono fun _ p => StateSpace.act_tensor (det_ok p.1) (det_ok p.2) _ _)

end
end FullBand

end OAI.NumberTheory.Transcendence.PeriodBounds
