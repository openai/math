module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Force

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Crew
open Rotor Wash

variable {E : Face p} {R : Rotor E} {ι : Type} (S : Crew R ι)

local notation "pii" => ((p : ℕ) : ι → QL p)

def offset (_ : Crew R ι) (g : G p) := bias p g • pii

lemma amp (n : E.SouthRow) (g) (x : ι → QL p) :
    E.sink g • x = χ p g • (x + x * S.offset g) := by
  rw [E.south n,mul_smul,tilt_eq,add_smul,one_smul,mul_comm (𝔭 p),mul_smul,
    offset,mul_smul_comm]
  rw [Algebra.smul_def (𝔭 p),𝔭,map_natCast,mul_comm pii]

variable [Finite ι]

lemma offset_across : S.I.Across S.offset := by
  refine ⟨(bias_cont p).smul continuous_const, fun _ => S.I.sm _ S.I.pval, fun g h => ?_⟩
  rw [diff_one]
  unfold offset
  rw [← sub_smul,← sub_smul,bias_mul,sub_sub,add_sub_cancel_left,mul_assoc,mul_smul]
  exact S.I.span (show 9 ≤ 6+6 by decide) _ (S.I.sm _ S.I.pval)

lemma offset_zero : S.offset (R.flat 0) - pii ∈ S.I 12 := by
  rw [← one_smul ℤ_[p] pii,offset, ← sub_smul]
  exact S.I.redzero (by rw [map_sub,R.bias_flat,ite_eq_left rfl,map_one,sub_self]) S.I.pval

lemma offset_one : S.offset (R.flat 1) ∈ S.I 12 :=
  S.I.redzero (by rw [R.bias_flat,ite_eq_right one_ne_zero]) S.I.pval

lemma shifted (n : E.SouthRow) (g h) :
    diff (χ p) S.c g h -
      (S.c g * S.a h + χ p g • (S.c h * (S.offset - S.a) g)) ∈ S.I (12+9) := by
  have law := S.c_law g h
  rw [diff,S.amp n,S.amp n,sub_eq_iff_eq_add] at law
  rw [diff,law,add_assoc,add_sub_assoc,add_sub_add_left_eq_sub,
    ← smul_add, ← smul_sub, ← smul_sub,Pi.sub_apply]
  apply S.I.sm
  have first : S.c h * (S.e g + S.a g) ∈ S.I (12+9) :=
    S.I.prod (S.c12 _) (S.cancel _)
  have second : S.c h * S.e g * S.offset g ∈ S.I (12+9) :=
    S.I.prod (S.I.mul (S.c12 _) (S.e7 _)) (S.offset_across.start _)
  convert add_mem first second using 1
  ring

private lemma tail_alg {A : Type} [CommRing A] (v w x y o t u : A) :
    v*u - 2*(y*w) =
      (v*x + v*x - (v*(x - (o - x)) + w*(y - (t - y)))) - (v*(o-u)+w*t) := by ring

lemma lower (n : E.SouthRow) : S.w 0 * pii - 2 * (S.x 1 * S.w 1) ∈ S.I 21 := by
  have d := Water.dam R.gate S.across (S.offset_across.sub S.across)
    S.ct_c S.c12 S.pin_c (S.shifted n)
  rw [Fin.sum_univ_two, ← R.down_long n] at d
  rw [show (12:ℕ)+9 = 21 by rfl] at d
  change S.w 0 * (S.x 0 - (S.offset (R.flat 0) - S.x 0)) +
      S.w 1 * (S.x 1 - (S.offset (R.flat 1) - S.x 1)) ∈ S.I 21 at d
  have w0 := S.weight_w 0
  rw [ww,ite_eq_left rfl] at w0
  have m : S.w 0 * S.x 0 ∈ S.I 21 := S.I.prod w0 (S.a7 _)
  have p0 : S.w 0 * (S.offset (R.flat 0) - pii) ∈ S.I 21 :=
    S.I.prod w0 S.offset_zero
  have p1 : S.w 1 * S.offset (R.flat 1) ∈ S.I 21 :=
    S.I.prod (S.c12 _) S.offset_one
  rw [tail_alg (S.w 0) (S.w 1) (S.x 0) (S.x 1)
    (S.offset (R.flat 0)) (S.offset (R.flat 1)) pii]
  exact sub_mem (sub_mem (add_mem m m) d) (add_mem p0 p1)

end Crew
end OAI.NumberTheory.RankCircuits.XL.Pit
