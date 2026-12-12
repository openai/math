module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.LinearSymmetry
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Conjugation

/-!
# Complex conjugation at macro scale

Additional transfer API. Following *Arithmetic estimates* and *p-adic Schanuel*;
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology LimitStates Matrix
open scoped Alphabet

variable [Digit] {α : Type} {B : Batch α} {t : Therm}
variable [FullBand.Core] [B.VanishingBatch]

section

variable {I : Type} [Finite I]

omit [B.VanishingBatch] in
lemma FullBand.conj_eq_act (a : ComplexBand B t I) :
    a.conj = a.act (fun _ : α => conjMatrix I) := rfl

lemma BandFamily.Shows.conj {x : ComplexBandFamily B t I} {a} (hx : x.Shows a) :
    x.conj.Shows a.conj := by
  classical
  let := Fintype.ofFinite I
  exact hx.act (Eventually.of_forall fun _ => isUnit_conjMatrix I)

namespace FullBand

lemma conj_conj (a : ComplexBand B t I) :
    a.conj.conj = a := by
  classical
  let := Fintype.ofFinite I
  have u : ∀ᶠ i in B.U, IsUnit ((fun _ : α => conjMatrix I) i) :=
    Eventually.of_forall fun _ => isUnit_conjMatrix I
  rw [conj_eq_act, conj_eq_act, ← act_mul u u]
  refine Eq.trans ?_ (act_one a)
  congr 1
  funext i
  exact conjMatrix_mul_self _

lemma Dshift_conj (a b : ComplexBand B t I) {s} (hs : 0 ≤ s) :
    a.conj.Dshift s b.conj = a.Dshift s b := by
  classical
  let := Fintype.ofFinite I
  exact Dshift_act (Eventually.of_forall fun _ => isUnit_conjMatrix I) _ _ hs

lemma D_conj (a b : ComplexBand B t I) : a.conj.D b.conj = a.D b :=
  Dshift_conj a b le_rfl

lemma sq_conj (a b : ComplexBand B t I) : a.conj.sq b.conj = a.sq b := by
  classical
  let := Fintype.ofFinite I
  exact sq_act (Eventually.of_forall fun _ => isUnit_conjMatrix I) _ _

lemma length_conj (a : ComplexBand B t I) : a.conj.length = a.length := by
  classical
  let := Fintype.ofFinite I
  rw [conj_eq_act, length_act (Eventually.of_forall fun _ => isUnit_conjMatrix I),
    ← Real.log_abs, abs_det_conjMatrix, Real.log_one]
  simp

lemma conj_le_conj {a b : ComplexBand B t I} : a.conj ≤ b.conj ↔ a ≤ b := by
  rw [le_iff, D_conj, le_iff]

def conjIso : ComplexBand B t I ≃o ComplexBand B t I where
  toFun := conj
  invFun := conj
  left_inv := conj_conj
  right_inv := conj_conj
  map_rel_iff' := conj_le_conj

lemma conj_inf (a b : ComplexBand B t I) : (a ⊓ b).conj = a.conj ⊓ b.conj :=
  OrderIso.map_inf FullBand.conjIso a b

lemma conj_sup (a b : ComplexBand B t I) : (a ⊔ b).conj = a.conj ⊔ b.conj :=
  OrderIso.map_sup FullBand.conjIso a b

variable [StateSpace.ActBlockLaw]
variable {J : Type} [Finite J]

lemma conj_creindex (e : I ≃ J) (a : ComplexBand B t I) :
    (a.creindex e).conj = a.conj.creindex e :=
  (a.shows.creindex e).conj.eq_of_eventuallyEq (a.shows.conj.creindex e)
    (Eventually.of_forall fun _ => StateSpace.conj_creindex ..)

lemma conj_ctensor (a : ComplexBand B t I) (b : ComplexBand B t J) :
    (a.ctensor b).conj = a.conj.ctensor b.conj :=
  (a.shows.ctensor b.shows).conj.eq_of_eventuallyEq (a.shows.conj.ctensor b.shows.conj)
    (Eventually.of_forall fun _ => StateSpace.conj_ctensor ..)

lemma conj_cpile (a : J → ComplexBand B t I) :
    (cpile a).conj = cpile (fun j => (a j).conj) :=
  (BandFamily.Shows.cpile fun j => (a j).shows).conj.eq_of_eventuallyEq
    (BandFamily.Shows.cpile fun j => (a j).shows.conj)
    (Eventually.of_forall fun i => StateSpace.conj_cpile fun j => (a j).rep i)

lemma conj_cfamily (a : I → ComplexBand B t Unit) :
    (cfamily a).conj = cfamily (fun j => (a j).conj) := by
  rw [cfamily_eq, cfamily_eq, conj_creindex, conj_cpile]

end FullBand

variable [StateSpace.ActLaw] [StateSpace.ActBlockLaw] [StateSpace.RealifyLaw]

omit [FullBand.Core] in
lemma BandFamily.Maxwell.conj {x : ComplexBandFamily B t I} (hx : x.Maxwell) : x.conj.Maxwell :=
  hx.mono fun _ h => h.conj

omit [FullBand.Core] in
lemma BandFamily.Good.conj {x : ComplexBandFamily B t I} (hx : x.Good) : x.conj.Good :=
  ⟨hx.localized.mono fun _ h => h.conj, hx.maxwell.conj⟩

lemma FullBand.Maxwell.conj {a : ComplexBand B t I} (ha : a.Maxwell) : a.conj.Maxwell := by
  obtain ⟨_,s,h⟩ := ha
  exact ⟨_, s.conj, h.conj⟩

end

namespace FullBand

variable [StateSpace.ActLaw] [StateSpace.ComplexFacts]
variable {I : Type} [Fintype I] [DecidableEq I]
variable {g : α → Matrix I I ℂ} (h : ∀ᶠ i in B.U, IsUnit (g i))
include h

omit [FullBand.Core] [B.VanishingBatch] [StateSpace.ActLaw] [StateSpace.ComplexFacts] in
lemma ev_unit_star :
    ∀ᶠ i in B.U, IsUnit ((fun i => (g i).map (starRingEnd ℂ)) i) := by
  simpa [isUnit_iff_isUnit_det, StateSpace.det_map_star] using h

lemma conj_label (a : ComplexBand B t I) :
    (a.label g).conj = a.conj.label (fun i => (g i).map (starRingEnd ℂ)) :=
  (a.shows.label h).conj.eq_of_eventuallyEq
    (a.shows.conj.label (ev_unit_star h)) (h.mono fun _ hi =>
      StateSpace.conj_label ((isUnit_iff_isUnit_det _).mp hi).ne_zero _)

lemma conj_wire (a : ComplexBand B t I) :
    (a.wire g).conj = a.conj.wire (fun i => (g i).map (starRingEnd ℂ)) :=
  (a.shows.wire h).conj.eq_of_eventuallyEq
    (a.shows.conj.wire (ev_unit_star h)) (h.mono fun _ hi =>
      StateSpace.conj_wire ((isUnit_iff_isUnit_det _).mp hi).ne_zero _)

end FullBand

end OAI.NumberTheory.Transcendence.PeriodBounds
