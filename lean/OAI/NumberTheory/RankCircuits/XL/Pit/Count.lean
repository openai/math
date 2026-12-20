module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Pile

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Dust
open Module

variable {M : Type} [AddCommGroup M] [Module (F p) M]

variable (D : Dust p M)

variable {x y : G p → M}

lemma Bare.sub {D : Dust p M} (hx : D.Bare x) (hy : D.Bare y) : D.Bare (x-y) :=
  ⟨hx.1.sub hy.1, fun h => by rw [Pi.sub_apply,hx.2,hy.2,sub_self]⟩

def spring := 1 - D.act (tau p)

open Finset

private lemma slide (f : ℕ → M) (n : ℕ) (h : f n = f 0) :
    ∑ i ∈ range n, f (i+1) = ∑ i ∈ range n, f i := by
  cases n with
  | zero => simp
  | succ n => rw [sum_range_succ,h,sum_range_succ']

lemma range_spring (hx : D.Bare x) : x (tau p) ∈ D.spring.range := by
  let f (i : ℕ) := x (tau p ^ i)
  have last : f D.L.e = f 0 := by
    dsimp [f]
    rw [pow_zero]
    exact (hx.2 ⟨_,D.L.tau_pow⟩).trans (hx.2 1).symm
  let t := ∑ i ∈ range D.L.e, f i
  have hi (i : ℕ) : f (i+1) = x (tau p) + D.act (tau p) (f i) :=
    (congrArg x (pow_succ' _ _)).trans (hx.1.law _ _)
  have he : (D.L.e : F p) • x (tau p) = D.spring t := by
    change _ = t - D.act (tau p) t
    rw [eq_sub_iff_add_eq]
    simpa only [hi,sum_add_distrib,sum_const,card_range,← map_sum,
      Nat.cast_smul_eq_nsmul] using slide f D.L.e last

  have en : (D.L.e : F p) ≠ 0 := fun e => D.L.tame ((CharP.cast_eq_zero_iff _ _ _).mp e)
  exact ⟨(D.L.e : F p)⁻¹ • t, by rw [map_smul,← he,inv_smul_smul₀ en]⟩

lemma bare_zero (hx : D.Bare x) (ht : x (tau p) = 0) :
    x (frob p) ∈ D.spring.ker ∧ (x (frob p) = 0 → x = 0) := by
  have x1 : x 1 = 0 := hx.2 1
  let S : Subgroup (G p) :=
    { carrier := {g | x g = 0}
      one_mem' := x1
      mul_mem' := fun {g h} (hg : x g = 0) (hh : x h = 0) =>
        show x (g*h) = 0 by rw [hx.1.law,hg,hh,map_zero,add_zero]
      inv_mem' := fun {g} (hg : x g = 0) =>
        show x g⁻¹ = 0 by
          have := hx.1.law g⁻¹ g
          rw [inv_mul_cancel,x1,hg,map_zero,add_zero] at this
          exact this.symm }
  have hc : IsClosed (S : Set (G p)) :=
    isOpen_compl_iff.mp (hx.1.locally ({0}ᶜ))
  have hw : wild p ≤ S := fun _ hg => hx.2 ⟨_,D.L.wild_le hg⟩
  constructor
  · let f := frob p
    have hi := inertia_generates p S hc hw ht
    have hz : x (f⁻¹ * tau p * f) = 0 := hi (by
      simpa only [inv_inv] using Subgroup.Normal.conj_mem inferInstance _ (tau_mem p) f⁻¹)

    have := hx.1.law f (f⁻¹ * tau p * f)
    rw [hz,map_zero,add_zero,mul_assoc f⁻¹,mul_inv_cancel_left,hx.1.law,ht,zero_add] at this
    exact show x f - D.act (tau p) (x f) = 0 from sub_eq_zero.mpr this.symm
  · intro hf
    have he := gloc_generates p S hc hw ht hf
    exact funext fun g => show g ∈ S by rw [he]; trivial

variable [Finite M]

lemma thin_bare : Thin p (finrank (F p) M) (Subtype D.Bare) := by
  let Q (x : G p → M) := D.Bare x ∧ x (tau p) = 0
  have z {x y} (hx : D.Bare x) (hy : D.Bare y) (h : x (tau p) = y (tau p)) : Q (x-y) :=
    ⟨hx.sub hy, sub_eq_zero.mpr h⟩
  have hq : Thin p (finrank (F p) D.spring.ker) (Subtype Q) := by
    refine (thin_module p D.spring.ker).inj
      (fun x => ⟨_,(D.bare_zero x.property.1 x.property.2).1⟩) ?_
    intro x y he
    have h := z x.property.1 y.property.1 (x.property.2.trans y.property.2.symm)
    have hf : x.val (frob p) = y.val (frob p) := congrArg Subtype.val he
    exact Subtype.ext (sub_eq_zero.mp ((D.bare_zero h.1 h.2).2 (sub_eq_zero.mpr hf)))
  rw [← D.spring.finrank_range_add_finrank_ker]
  exact thin_step (thin_module p D.spring.range) hq
    (fun x => ⟨_,D.range_spring x.property⟩)
    (fun x y he => z x.property y.property (congrArg Subtype.val he))

/-- Dimension upper bound, by tracing Kummer grades. -/
theorem count {h : ℕ} (top : Thin p h (Subtype D.Top)) :
    Thin p (h + 2 * finrank (F p) M) (Subtype D.Fleck) := by
  rw [two_mul]
  exact D.pay_all D.thin_bare top

theorem count_no_top (h : ∀ z, D.Top z → z = 0) :
    Thin p (2 * finrank (F p) M) (Subtype D.Fleck) := by
  have : Subsingleton (Subtype D.Top) := ⟨fun x y =>
    Subtype.ext ((h _ x.property).trans (h _ y.property).symm)⟩
  rw [← zero_add (2*_)]
  exact D.count (thin_zero ..)

end Dust
end OAI.NumberTheory.RankCircuits.XL.Pit
