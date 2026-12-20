module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Tip
public import OAI.NumberTheory.RankCircuits.XL.Pit.Lantern
import Mathlib.NumberTheory.Padics.ProperSpace

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Cascade

def z (p : Nat.Primes) (n : ℕ) := via p (zeta ((p : ℕ)^n))

lemma z_spec (p : Nat.Primes) (n) : IsPrimitiveRoot (z p n) ((p : ℕ)^n) :=
  via_primitive p (pow_ne_zero _ p.2.ne_zero)

def root (a : ℤ_[p]) (n : ℕ) := z p n ^ (PadicInt.toZModPow n a).val

lemma cont (p : Nat.Primes) (n) : Continuous fun a : ℤ_[p] => root a n :=
  (continuous_of_discreteTopology (f := fun b : ZMod ((p : ℕ)^n) => z p n ^ b.val)).comp
    (continuous_toZModPow n)

lemma inj : Injective (root (p := p)) := fun _ _ e =>
  PadicInt.ext_of_toZModPow.mp fun n => root_injective (z_spec p n) (congrFun e n)

lemma step (a : ℤ_[p]) (n : ℕ) : root a (n+1) ^ (p : ℕ) = root a n := by
  have e : z p (n+1) ^ (p : ℕ) = z p n := by
    rw [z,z,pow_succ', ← map_pow,zeta_pow p.2.ne_zero]
  rw [root,pow_right_comm,e,root, ← PadicInt.cast_toZModPow n (n+1) (Nat.le_succ _)]
  exact (root_cast (z_spec p n).pow_eq_one (pow_dvd_pow _ (Nat.le_succ _)) _).symm

lemma atOne (a : ℤ_[p]) : root a 1 = μ (PadicInt.toZMod a) := by
  rw [μ, ← cast_toZModPow_one,root_cast (via_primitive p p.2.ne_zero).pow_eq_one,
    root,z,congrArg zeta (pow_one _)]

lemma add (a b : ℤ_[p]) (n) : root (a+b) n = root a n * root b n := by
  rw [root,map_add,root_add (z_spec p n).pow_eq_one,root,root]

lemma act (g : G p) (a : ℤ_[p]) (n) : root (χ p g * a) n = g (root a n) := by
  rw [root,map_mul,root_mul (z_spec p n).pow_eq_one,root,map_pow,
    cycl_pow_loc p p g (z_spec p n).pow_eq_one,χ_cycl]

lemma onto {f : ℕ → QL p} (hf : ∀ n, f (n+1) ^ (p : ℕ) = f n) (h : f 0 = 1) :
    ∃ a, ∀ n, root a n = f n := by
  let S n := {a | root a n = f n}
  have hc (n) : IsClosed (S n) := isClosed_eq (cont p n) continuous_const
  have hm : Antitone S := antitone_nat_of_succ_le fun n a (ha : _ = _) =>
    show _ = _ from by rw [← step,ha,hf]
  have ne (n) : (S n).Nonempty := by
    have fn : f n ^ (p : ℕ)^n = 1 := by
      induction n with
      | zero => simp [h]
      | succ n ih => rw [pow_succ',pow_mul,hf,ih]
    obtain ⟨i,_,hi⟩ := (z_spec p n).eq_pow_of_pow_eq_one fn
    exact ⟨i,show _ = _ from by rw [root,map_natCast,root_nat (z_spec p n).pow_eq_one,hi]⟩
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    hm.directed_ge ne (fun n => (hc n).isCompact) hc
  exact ⟨a,Set.mem_iInter.mp ha⟩

lemma sequence {B : G p → F p} (hB : Tip (ω p) B) :
    ∃ r : ℕ → QL p, (∀ n, r n ≠ 0) ∧ (∀ n, r (n+1) ^ (p : ℕ) = r n) ∧
      ∀ g : G p, g (r 1) = μ (B g) * r 1 := by
  obtain ⟨x,hx,e⟩ := finds_glow (H := ⊤) (c := fun g => B g.val)
    (hB.cont.comp continuous_subtype_val) (fun g j => hB.law g.val j.val)
  choose s hs using fun y : QL p => IsAlgClosed.exists_pow_nat_eq y p.2.pos
  let r : ℕ → QL p
    | 0 => x ^ (p : ℕ)
    | n+1 => s^[n] x
  have recu (n) : r (n+1) ^ (p : ℕ) = r n := by
    cases n with
    | zero => rfl
    | succ n => change (s^[n+1] x) ^ _ = _; rw [iterate_succ_apply',hs]
  refine ⟨r,fun n => ?_,recu,fun g => e ⟨g,trivial⟩⟩
  induction n with
  | zero => exact pow_ne_zero _ hx
  | succ n ih => exact fun h => ih (by rw [← recu,h,zero_pow p.2.ne_zero])

end Cascade

open Cascade

lemma Tip.rise {B : G p → F p} (hB : Tip (ω p) B) :
    ∃ b : G p → ℤ_[p], Continuous b ∧ (∀ g, PadicInt.toZMod (b g) = B g) ∧
      ∀ g h, b (g*h) = b g + χ p g * b h := by
  obtain ⟨r,ne,rr,re⟩ := sequence hB
  choose b hb using fun g : G p => onto (f := fun n => g (r n) / r n)
    (fun n => by rw [div_pow,← map_pow,rr])
    ((div_eq_one_iff_eq (ne _)).mpr (by rw [← rr,map_pow,re,mul_pow,μ_pow,one_mul]))
  refine ⟨b, ?_, fun g => μ_inj ?_, fun g h => inj (funext fun n => ?_)⟩
  · have cr : Continuous (root (p := p)) := continuous_pi (Cascade.cont p)
    apply (cr.isClosedEmbedding inj).isInducing.continuous_iff.mpr
    refine continuous_pi fun n => ?_
    simp only [comp_apply,hb]
    exact ((locally_eval _ (r n)).comp (· / r n)).continuous
  · rw [← atOne,hb,re,mul_div_cancel_right₀ _ (ne _)]
  · rw [Cascade.add,act,hb,hb,hb,AlgEquiv.mul_apply,map_div₀,mul_comm,
      div_mul_div_cancel₀ ((map_ne_zero g).mpr (ne n))]

end OAI.NumberTheory.RankCircuits.XL.Pit
