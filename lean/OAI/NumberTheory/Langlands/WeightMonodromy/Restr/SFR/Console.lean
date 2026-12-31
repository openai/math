module

public import OAI.NumberTheory.Langlands.ATBasic
public import Mathlib.Topology.Sets.Closeds
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
Simultaneously represent commuting idempotents as clopens.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

open TopologicalSpace

variable {C D : Ac.{0}}

structure Console (J : AF C D) where
  S : Type
  [topology : TopologicalSpace S]
  [compact : CompactSpace S]
  op : Clopens S → AT J J
  inj : Function.Injective op
  op_top : op ⊤ = AT.id _
  op_inf (U V) : op (U ⊓ V) = (op U).seq (op V)
  op_compl (U) : op Uᶜ = AT.id _ - op U

attribute [instance] Console.topology Console.compact

namespace Console

variable {J : AF C D}

private local instance : Ring (AT J J) where
  __ := (inferInstance : AddCommGroup (AT J J))
  mul := AT.seq
  one := AT.id _
  mul_assoc := AT.seq_assoc
  one_mul := AT.id_seq
  mul_one := AT.seq_id
  left_distrib := AT.seq_add
  right_distrib := AT.add_seq
  zero_mul x := show (0 : AT J J).seq x = 0 from AT.ext fun _ => Mor.zero_seq _ _
  mul_zero x := AT.ext fun _ => Mor.seq_zero _ _

open scoped IsMulCommutative in
open PrimeSpectrum in
private theorem realize (R : Subring (AT J J)) [IsMulCommutative R] :
    ∃ W : Console J, ∀ x ∈ R, IsIdempotentElem x → x ∈ Set.range W.op := by
  let e := (isIdempotentElemEquivClopens (R := R)).symm
  let v (x : {e : R // IsIdempotentElem e}) := x.val.val
  let W : Console J := {
    S := PrimeSpectrum R
    op U := (e U).val.val
    inj := Subtype.val_injective.comp (Subtype.val_injective.comp e.injective)
    op_top := congrArg v isIdempotentElemEquivClopens_symm_top
    op_inf U V := congrArg v (isIdempotentElemEquivClopens_symm_inf U V)
    op_compl U := congrArg v (isIdempotentElemEquivClopens_symm_compl U)
  }
  refine ⟨W, ?_⟩
  intro x hx hi
  obtain ⟨U, h⟩ := e.surjective ⟨⟨x,hx⟩, Subtype.ext hi⟩
  exact ⟨U, congrArg v h⟩

theorem create (T : Set (AT J J)) (idem : ∀ x ∈ T, x.seq x = x)
    (comm : ∀ x ∈ T, ∀ y ∈ T, x.seq y = y.seq x) :
    ∃ W : Console J, T ⊆ Set.range W.op := by
  have : IsMulCommutative (Subring.closure T) := Subring.isMulCommutative_closure fun x hx y hy _ => comm x hx y hy
  obtain ⟨W, h⟩ := realize (Subring.closure T)
  exact ⟨W, fun x hx => h x (Subring.subset_closure hx) (idem x hx)⟩

variable (W : Console J) (U V : Clopens W.S)

theorem idem : (W.op U).seq (W.op U) = W.op U := by rw [← W.op_inf, inf_idem]

theorem op_bot : W.op ⊥ = 0 := by
  rw [← compl_top, W.op_compl, W.op_top, sub_self]

theorem disjoint (h : Disjoint U V) : (W.op U).seq (W.op V) = 0 := by
  rw [← W.op_inf, h.eq_bot, W.op_bot]

theorem op_sup (h : Disjoint U V) : W.op (U ⊔ V) = W.op U + W.op V := by
  rw [← compl_compl (U ⊔ V), compl_sup, W.op_compl, W.op_inf, W.op_compl, W.op_compl]
  change 1 - (1 - W.op U) * (1 - W.op V) = _
  have e : W.op U * W.op V = 0 := W.disjoint U V h
  rw [sub_mul, one_mul, mul_sub, mul_one, e, sub_zero, sub_sub, sub_sub_cancel, add_comm]

end Console
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
