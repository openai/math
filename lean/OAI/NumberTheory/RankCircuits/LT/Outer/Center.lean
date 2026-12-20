module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Reply
public import OAI.NumberTheory.RankCircuits.XL.Seed.Palette
import OAI.NumberTheory.RankCircuits.LT.Outer.Score
import OAI.NumberTheory.RankCircuits.LT.Outer.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

open scoped Classical

private lemma score_out : Score (fun p => if fr p ∉ inside then 2 else 0) 1 := by
  have s := (score_residue (m := trio) (a := -1) isUnit_one.neg).mul 2
  have : (2 : ℂ) * (trio.val.totient : ℂ)⁻¹ = 1 := by
    rw [Nat.totient_prime trio.prop, show trio.val-1=2 by decide]
    norm_num
  rw [this] at s
  refine s.congr ?_
  filter_upwards [eventually_cofinite_ne trio] with q h
  have e : (cycl₁ trio (fr q) : ZMod trio) = q := cycl₁_frob h.symm
  by_cases m : fr q ∈ inside
  · rw [← e,mem_inside.mp m,ite_eq_right (by decide),ite_eq_right (not_not.mpr m),mul_zero]
  · rw [← e,cycl_out m,ite_eq_left rfl,ite_eq_left m,mul_one]

namespace Oct

variable (o : Oct) [Scout]

private lemma score_id : ∃ d : ℝ, 0 < d ∧
    Score (fun p => if o.ρ (fr p) = 1 then 1 else 0) d := by
  let := Fintype.ofFinite o.ρ.range
  let r := o.ρ.rangeRestrict
  have lc : IsLocallyConstant r :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun g =>
      ((IsLocallyConstant.iff_eventually_eq _).mp o.local_rho g).mono fun _ e => Subtype.ext e
  have test (g : GQ) (x : o.ρ.range) :
      x⁻¹ * r g * x = 1 ↔ o.ρ g = 1 := by
    rw [mul_assoc, inv_mul_eq_one, eq_comm (a := x), mul_eq_right]
    exact Subtype.ext_iff
  have s := Scout.score r lc o.ρ.rangeRestrict_surjective 1 (fun x => by
    rintro ⟨n,e⟩
    dsimp only at e
    rw [one_zpow,eq_comm,test] at e
    exact conj_out (o.quats_inside (o.scalar_mem (Or.inl e))))
  let n : ℝ := Fintype.card o.ρ.range
  refine ⟨n⁻¹,by unfold n; positivity,?_⟩
  rw [← mul_one ((n⁻¹:ℝ):ℂ)]
  refine (s.mul _).congr (Eventually.of_forall ?_)
  intro p; simp only [test, Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  dsimp [n]; push_cast; apply inv_mul_cancel_left₀; exact_mod_cast Fintype.card_ne_zero

/-- Trivial central character is impossible for an occurrence yielding
the replies on a cofinite set of primes: trace second moment would
exceed one, using outside density 1/2 and positive complete-split density. -/
theorem center {t : Primes → ℂ} {S : Set Primes}
    (cof : S ∈ cofinite) (band : Band t S)
    (ev : ∀ᶠ q in cofinite, o.Reply (fr q) 1 (t q)) : False := by
  obtain ⟨d,hd,s⟩ := o.score_id
  refine (show 1 < (1+(d:ℂ)).re by simpa).not_ge (band.score cof (score_out.add s) ?_)
  filter_upwards [ev] with q r
  by_cases e : o.ρ (fr q) = 1
  · have m := o.scalar_mem (Or.inl e)
    rw [ite_eq_right (not_not.mpr (o.quats_inside m)),ite_eq_left e,r.raw m,o.tr_scalar_one e]
    norm_num
  rw [ite_eq_right e,add_zero]
  split
  · next h => simpa using r.large h
  · simp

end Oct

end OAI.NumberTheory.RankCircuits.LT.Outer
