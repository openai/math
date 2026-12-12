module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Registry
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Velocity
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-!
# The values are intrinsic

At fixed PureWitness and minus generator, the **set of values** (varying the
Betti lift) is exactly independent of which calibrated geometric extension.
This is because movements on their difference are zero on the minus side,
but stable by the Hodge torus; hence zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys.UnitSequence

open Matrix RegEdge

variable {I : Type*} {h : HT → I}
variable {n e : Type} [DecidableEq n] [Fintype n] [DecidableEq e] [Fintype e]
variable {V : RSys ⊥ I n} {E : RSys ⊥ I e}
variable {S : V.UnitSequence E}

theorem Regular.real_sub {u v} (r : Regular V E h)
    (hu : S.HasValue h u) (hv : S.HasValue h v) :
    (V.jump ccGal).val *ᵥ (u - v) = u - v := by
  obtain ⟨a,b,ha,hb,eb⟩ := hu
  obtain ⟨a',c,ha',hc,ec⟩ := hv
  obtain rfl : a = a' := (r.filteredLift S).unique ha ha'
  apply S.inj
  refine (S.hom_ι.gen_mulVec (JumpGen I ccGal) (u-v)).trans ?_
  change (E.jump ccGal).val *ᵥ _ = _
  rw [mulVec_sub S.ι, eb, ec, sub_sub_sub_cancel_left, mulVec_sub, hb.2.2, hc.2.2]

theorem Regular.hasValue_iff {u} (r : Regular V E h)
    (hu : S.HasValue h u) (v : n → ℂ) :
    S.HasValue h v ↔ IsRationalPoint ℚ (v - u) ∧
      (V.jump ccGal).val *ᵥ (v - u) = v - u := by
  constructor
  · intro hv
    refine ⟨fun σ hσ => S.inj ?_, r.real_sub hv hu⟩
    obtain ⟨a,b,ha,hb,eb⟩ := hu
    obtain ⟨a',c,ha',hc,ec⟩ := hv
    obtain rfl : a = a' := (r.filteredLift S).unique ha ha'
    nth_rw 1 [← S.hom_ι.rat σ hσ]
    rw [← twist_matrix_mulVec, mulVec_sub, ec, eb, sub_sub_sub_cancel_left,
      twist_sub, hb.2.1 σ hσ, hc.2.1 σ hσ]
  · rintro ⟨hz,h⟩; simpa using hu.shift hz h

theorem Regular.subquotient_centered {u} (r : Regular V E h) (hu : S.HasValue h u) :
    ((V.restrict ⊥ h).centeredExtension u).Subquotient (E.restrict ⊥ h) := by
  obtain ⟨t,hc,F,hom,bij,-⟩ := r.normal hu
  have e : (V.restrict ⊥ h).centeredExtension u =
      (V.affineExtension u t).restrict ⊥ h := by
    refine RSys.ext rfl (funext fun i => ?_)
    rw [centeredExtension_T, restrict_T, restrict_T, affineExtension_T, hc]
  rw [e]
  exact .of_mono (hom.restrict le_rfl h) bij.1

end OAI.NumberTheory.Transcendence.Groups.RSys.UnitSequence

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.PureWitness

open Groups Matrix Movement

variable {O : Orbit} {m : ℕ} {U : RSys ⊥ HT O.Ax}
variable {u v : O.Ax → ℂ} {P : RSys.Pred ⊥ HT}

theorem minus_rigid (W : PureWitness O m U) (gen : P.IsHGeneric id)
    (hu : P (U.centeredExtension u)) (hv : P (U.centeredExtension v))
    (minus : u ∘ Sum.inr = v ∘ Sum.inr) :
    IsRationalPoint ℚ (u - v) := by
  obtain ⟨a,h⟩ := gen.movement_action (w := wt m) (by unfold wt; omega)
  have mn (φ : Move) : (ev u φ - ev v φ) ∘ Sum.inr = 0 := by
    funext i
    rw [Function.comp_apply, Pi.sub_apply, ev_apply, ev_apply,
      show u (.inr i) = v (.inr i) from congrFun minus i, sub_self]
    rfl
  have z (φ : Move) : ev u φ = ev v φ := by
    apply sub_eq_zero.mp
    apply W.detect_minus (mn _)
    let i : RSys.Gen ⊥ HT := .inl distinguish
    change ((U.gen i).val *ᵥ _) ∘ _ = _
    rw [mulVec_sub, ← h W.pureWeight hu, ← h W.pureWeight hv]
    exact mn _
  intro σ _
  have zz := z (delta σ)
  rwa [twist_sub, sub_eq_sub_iff_sub_eq_sub]

variable {x : O → ℂ}

theorem ExactFormula.minus_eq {W : PureWitness O m U}
    (fu : W.ExactFormula x u) (fv : W.ExactFormula x v) :
    u ∘ Sum.inr = v ∘ Sum.inr :=
  W.detectsMinus.inj (funext fun i => (fu i).trans (fv i).symm)

variable {I : Type*} {h : HT → I}
variable {V : RSys ⊥ I O.Ax} {n : Type} [DecidableEq n] [Fintype n]
variable {E : RSys ⊥ I n} {S : V.UnitSequence E}
variable (W : PureWitness O m (V.restrict ⊥ h))

include W in
private theorem cm (z : O.Ax → ℂ) :
    (V.jump conjGal).val *ᵥ z = z ↔ z ∘ Sum.inr = 0 := by
  have c : V.jump conjGal = O.c := W.jump_conj
  rw [c]
  constructor
  · intro e; exact funext fun i =>
      neg_eq_self.mp ((O.c_mulVec_inr z i).symm.trans (congrFun e (.inr i)))
  · intro e
    ext (i | i)
    · exact O.c_mulVec_inl ..
    · rw [O.c_mulVec_inr, show z (.inr i) = 0 from congrFun e i, neg_zero]

theorem exact_values (gen : P.IsHGeneric id) (closed : P.TensorClosed)
    (r : RSys.UnitSequence.Regular V E h) (g : P (E.restrict ⊥ h))
    (hu : S.HasValue h u) (fu : W.ExactFormula x u) :
    S.HasValue h v ↔ W.ExactFormula x v ∧
      P ((V.restrict ⊥ h).centeredExtension v) := by
  constructor
  · intro hv
    refine ⟨?_, closed.subquotient g (r.subquotient_centered hv)⟩
    have mn : v ∘ Sum.inr = u ∘ Sum.inr :=
      sub_eq_zero.mp ((W.cm _).mp (r.real_sub hv hu))
    intro i
    rw [mn]
    exact fu i
  · rintro ⟨fv,pv⟩
    have mn := fv.minus_eq fu
    exact (r.hasValue_iff hu _).mpr
      ⟨W.minus_rigid gen pv (closed.subquotient g (r.subquotient_centered hu)) mn,
        (W.cm _).mpr (sub_eq_zero.mpr mn)⟩

end OAI.NumberTheory.Transcendence.MixedTate.Modular.PureWitness
