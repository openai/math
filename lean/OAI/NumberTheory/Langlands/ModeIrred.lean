module

public import OAI.NumberTheory.Langlands.TimeMode.Mode
import OAI.Analysis.Langlands.CharExists
import OAI.NumberTheory.Langlands.UOpsBasic
import OAI.NumberTheory.Langlands.FRep.Unitary
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Pure modes classify finite-dimensional continuous irreducible unitary
representations of the time group. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace TimeMode

variable (p : TimeMode G)

/-- Restriction to the angular group. -/
theorem rep_comp_inr : p.rep.comp (MonoidHom.inr _ _) = p.1.rep := by
  apply congrArg FRep.of
  refine DFunLike.ext _ _ fun g => ?_
  change p.act (1, g) = p.1.act g
  rw [act_apply]
  simp

/-- Formula as a twist. -/
theorem rep_eq_twist :
    p.rep = (p.1.rep.comp (MonoidHom.snd _ _)).twist
      ((timeChar (-p.2)).toMonoidHom.comp (MonoidHom.fst _ _)) := by
  apply congrArg FRep.of
  exact DFunLike.ext _ _ (fun z => p.act_apply z)

theorem simple : p.rep.Simple :=
  FRep.simple_of_comp (f := MonoidHom.inr _ _) (p.rep_comp_inr.symm ▸ p.1.simple)

theorem simple_cl : p.urep.cl.Simple := (URep.simple_cl _).mpr p.simple

/-- Irreducible class of a mode. -/
def irred : UDual (TimeGroup G) :=
  ⟨p.urep.cl, p.simple_cl⟩

theorem irred_val : p.irred.val = p.urep.cl := rfl

theorem irred_iso : p.irred.rep.Iso p.rep := p.urep.cl_iso

theorem dim_pos : 0 < p.dim := p.simple.dim_pos.trans_le p.urep.dim_rep.le

theorem irred_dim : p.irred.dim = p.dim :=
  p.irred.urep.dim_rep.symm.trans (p.irred_iso.dim.trans p.urep.dim_rep)

theorem irred_char : p.irred.char = p.char :=
  p.irred.urep.char_rep.symm.trans (p.irred_iso.char.trans p.urep.char_rep)

theorem irred_injective : Function.Injective (irred (G := G)) := by
  intro p q h
  have e : p.rep.Iso q.rep := p.irred_iso.symm.trans (by rw [h]; exact q.irred_iso)
  have ha : p.1 = q.1 := by
    rw [← UDual.iso_iff, ← rep_comp_inr, ← rep_comp_inr]
    exact e.comp _
  refine TimeMode.ext ha (neg_injective (timeChar_injective ?_))
  refine DFunLike.ext _ _ fun x => ?_
  have hc : p.char (x,1) = q.char (x,1) := by rw [← irred_char, ← irred_char, h]
  rw [char_apply, char_apply, ha] at hc
  have hd : q.1.char 1 ≠ 0 := q.1.urep.char_one.trans_ne (by exact_mod_cast q.dim_pos.ne')
  exact mul_right_cancel₀ hd hc

end TimeMode

open scoped InnerProductSpace

/-- A simple representation acts through a character on time. -/
theorem URep.time_scalar (X : URep (TimeGroup G)) (h : X.rep.Simple) :
    ∃ t : ℝ, ∀ x, X.act (x,1) = timeChar t x • (1 : Module.End ℂ X.Space) := by
  have : Nontrivial X.Space := h.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : X.Space)
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let f (x : Multiplicative ℝ) := ⟪v, X.act (x,1) v⟫_ℂ / ⟪v, v⟫_ℂ
  have hf (x) : X.act (x,1) = f x • (1 : Module.End ℂ X.Space) := by
    have hs : ∃ a : ℂ, X.act (x,1) = a • (1 : Module.End ℂ X.Space) :=
      h.exists_smul_of_commutes (X.rep.ρ (x,1)) (fun z => Commute.map (by
        show (x,1) * z = z * (x,1)
        apply Prod.ext (mul_comm x z.1)
        simp) X.rep.ρ)
    obtain ⟨a, ha⟩ := hs
    have he : f x = a := by
      dsimp only [f]
      rw [ha, LinearMap.smul_apply, Module.End.one_apply, inner_smul_right,
        mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr hv)]
    rw [he, ha]
  have he (x) : X.act (x,1) v = f x • v := by rw [hf]; rfl
  let χ : Multiplicative ℝ →ₜ* ℂ :=
    { toFun := f
      map_one' := smul_left_injective ℂ hv (by
        dsimp only
        rw [← he, show (1,1) = (1 : TimeGroup G) from rfl,
          map_one, one_smul]
        rfl)
      map_mul' := fun x y => smul_left_injective ℂ hv (by
        dsimp only
        rw [← he, show (x*y,1) = (x,1) * ((y,1) : TimeGroup G) by ext <;> simp,
          map_mul, Module.End.mul_apply, he, map_smul, he, ← mul_smul, mul_comm])
      continuous_toFun := (continuous_const.inner
        ((X.continuous_act v).comp (continuous_id.prodMk continuous_const))).div_const _ }
  obtain ⟨t, ht⟩ := exists_timeChar χ fun x =>
    mul_right_cancel₀ hnv (show ‖f x‖ * ‖v‖ = 1 * ‖v‖ by
      rw [← norm_smul, ← he, X.norm_act, one_mul])
  exact ⟨t, by rw [ht]; exact hf⟩

namespace TimeMode

theorem irred_surjective : Function.Surjective (irred (G := G)) := by
  intro X
  obtain ⟨t, ht⟩ := X.urep.time_scalar X.simple
  let V := X.rep.comp (MonoidHom.inr _ _)
  let π := MonoidHom.snd (Multiplicative ℝ) G
  let χ := (timeChar t).toMonoidHom.comp (MonoidHom.fst _ G)
  have he : X.rep = (V.comp π).twist χ := by
    apply congrArg FRep.of
    refine DFunLike.ext _ _ ?_
    rintro ⟨x,g⟩
    change X.urep.act (x,g) = timeChar t x • X.urep.act (1,g)
    rw [show (x,g) = (x,1) * (1,g) by ext <;> simp, map_mul, ht, smul_mul_assoc, one_mul]
  have hs : V.Simple := by
    refine FRep.simple_of_comp (f := π) ((FRep.simple_twist χ).mp ?_)
    rw [← he]
    exact X.simple
  have hu : V.UNITARY :=
    X.urep.rep_UNITARY.comp _ (continuous_const.prodMk continuous_id)
  let y : UDual G := ⟨V.ucl hu, (V.simple_ucl hu).mpr hs⟩
  let p : TimeMode G := (y, -t)
  refine ⟨p, (UDual.iso_iff ..).mp (p.irred_iso.trans ?_)⟩
  rw [rep_eq_twist, show -p.2 = t from neg_neg _, he]
  exact ((V.ucl_iso hu).comp π).twist χ

/-- Classification of irreducible finite-dimensional unitary representations
of the time group. -/
def equivUDual (G : Type*) [Group G] [TopologicalSpace G] :
    TimeMode G ≃ UDual (TimeGroup G) :=
  Equiv.ofBijective irred ⟨irred_injective, irred_surjective⟩

@[simp] theorem equivUDual_apply (p : TimeMode G) : equivUDual G p = p.irred := rfl

@[simp] theorem irred_symm (x : UDual (TimeGroup G)) : ((equivUDual G).symm x).irred = x :=
  (equivUDual G).apply_symm_apply _

@[simp] theorem symm_irred (p : TimeMode G) : (equivUDual G).symm p.irred = p :=
  (equivUDual G).symm_apply_apply _

@[simp] theorem irred_inj {p q : TimeMode G} : p.irred = q.irred ↔ p = q :=
  irred_injective.eq_iff

@[simp] theorem iso_iff (p q : TimeMode G) : p.rep.Iso q.rep ↔ p = q := by
  rw [← irred_inj]
  exact URep.cl_eq_iff.symm.trans (show p.irred.val = q.irred.val ↔ _ from
    ⟨UDual.ext, congrArg _⟩)

end TimeMode
end OAI.NumberTheory.Langlands
