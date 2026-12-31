module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermLocal
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Support
public import OAI.NumberTheory.Langlands.Adjunction
import OAI.NumberTheory.Langlands.HilbRep.TensorOps
import OAI.NumberTheory.Langlands.BinaryLower

/-!
# Archimedean support of the packet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

open Filter _root_.MeasureTheory MGL _root_.Topology

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {π : HilbRep (MGL n (Adele F))} {L : π.ASmooth →ₗ[ℂ] ℂ}
  {ι : Type} [Fintype ι] [LinearOrder ι] {s : Blocks n ι}

local notation "G" => MGL n (Adele F)

open HilbRep _root_.NumberField

private lemma rep_ext {H E : Type} [Group H] [TopologicalSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {ρ ρ' : H →* E →L[ℂ] E} {c c'}
    (h : ∀ x, ρ x = ρ' x) : HilbRep.mk E ρ c = HilbRep.mk E ρ' c' := by
  cases DFunLike.ext _ _ h
  rfl

namespace Packet

open Langlands

variable (p : Packet π s) (v : Place F)

def chars (z : ι → ℂ) (i) : MGL (s.size i) v.Comp →ₜ* ℂˣ :=
  (LocalChar.normPow _ (z i)).comp detC

variable (s) in
def shift (z : ι → ℂ) : (∀ i, MGL (s.size i) v.Comp) →ₜ* ℂˣ where
  toFun g := ∏ i, chars (s := s) v z i (g i)
  map_one' := by simp
  map_mul' := by intros; simp [Finset.prod_mul_distrib]
  continuous_toFun := continuous_finsetProd _ fun i _ =>
    (chars (s := s) v z i).continuous.comp (continuous_apply i)


lemma chars_apply (z : ι → ℂ) (i) (g) :
    (chars (s := s) v z i g : ℂ) = nu (z i) g := by
  dsimp [chars]
  have h := detNorm_pos g
  rw [nu_apply, LocalChar.coe_normPow, Complex.cpow_def_of_ne_zero (by exact_mod_cast h.ne'),
    ← Complex.ofReal_log h.le, mul_comm]
  rfl

lemma shift_prod (z : ι → ℂ) (g) :
    (shift s v z g : ℂ) = ∏ i, (chars v z i (g i) : ℂ) :=
  Units.coe_prod _ _

lemma shift_apply (z : ι → ℂ) (g) :
    (shift s v z g : ℂ) = ∏ i, nu (z i) (g i) := by
  simp only [shift_prod, chars_apply]

lemma tensorTwist (z : ι → ℂ) :
    tensor (fun i => ((p.τ i).loc v).rep.detTwist (LocalChar.normPow _ (z i))) =
    (p.localOut v).twist (shift s v z) := by
  apply rep_ext
  intro g
  change (tensor (fun i => ((p.τ i).loc v).rep.twist (chars (s := s) v z i))).ρ g =
    ((p.localOut v).twist (shift s v z)).ρ g
  rw [tensor_twist_ρ, ← shift_prod]
  rfl

variable {p v}

lemma Equivariant.lower {X : Type} {act : MGL n v.Comp → X → X} {T : X → p.localOut v}
    (h : p.Equivariant v act T) (ha : ∀ g k x, act (g*k) x = act g (act k x))
    (g : s.lower v.Comp) (x) :
    T (act g x) = T (act (s.block (s.lowerProj g)) x) := by
  let b : s.lower v.Comp := ⟨_, s.block_mem_lower (s.lowerProj g)⟩
  have hu : (g*b⁻¹).val ∈ s.lowerUnipotent v.Comp := by
    rw [s.mem_lowerUnipotent_iff_proj, map_mul, map_inv,
      show s.lowerProj b = _ from s.lowerProj_block _, mul_inv_cancel]
  conv_lhs => rw [show g.val = (g*b⁻¹).val * b.val by simp]
  rw [ha, h.unip _ hu]

variable [HasFlath] [HaveAutoApprox] [HasArchAdjunction]
    {σ : HilbDual (MGL n (Adele F))}

lemma arch (p : Packet σ.rep s) (v : InfinitePlace F) :
    (s.parInd (fun i => ((p.τ i).loc v).rep.detTwist (LocalChar.normPow _ (p.b i)))).SmoothTo
      (σ.loc v).rep := by
  obtain ⟨T, h⟩ := p.local_arch v
  unfold Blocks.parInd
  rw [p.tensorTwist v (fun i => (p.b i : ℂ))]
  refine s.lowerAdjunction _ (σ.loc v).unitary (σ.loc v).irred (p.local_unitary v)
    (shift s v.toPlace (fun i => -(p.b i : ℂ))) _ (fun g => ?_) T ?_ (fun g x => ?_)
  · rw [shift_apply, shift_apply, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [show -(p.b i : ℂ) = ↑(-p.b i) by simp]
    have hreal := Complex.ofReal_cpow (detNorm_pos (g i)).le (-p.b i)
    rw [nu_apply, ← hreal, Complex.conj_ofReal, hreal, ← nu_apply, ← nu_add]
    simp [nu_apply]
  · obtain ⟨x, hx⟩ := h.ne
    exact fun he => hx (by rw [he]; rfl)
  · rw [Blocks.lowerSpec_emb, Subgroup.coe_subtype, h.lower, h.levi, shift_apply]
    · rfl
    · intro g k x; rw [map_mul]; rfl

end Packet

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term
