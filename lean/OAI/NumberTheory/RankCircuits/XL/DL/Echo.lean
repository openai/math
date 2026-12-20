module
public import OAI.NumberTheory.RankCircuits.XL.DL.Ink

/-!
# Whittaker values
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes}

/-- Multiplicative unnormalized Whittaker values. -/
structure Echo {R : Type*} [CommRing R] (L : G q → R) : Prop where
  one : L 1 = q.val
  scalar' (g s) : L (g * scalar s) = L g
  mult (g h) : bite (fun x => L (g * x * h)) = L g * L h

def rightRep (R : Type*) [CommRing R] {H : Type*} [Group H]
    {V : Type*} [AddCommGroup V] [Module R V] :
    Representation R H (H → V) where
  toFun g :=
    { toFun := fun f x => f (x * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f x; exact congrArg f (mul_one x)
  map_mul' := by
    intro g h; ext f x
    exact congrArg f (mul_assoc x g h).symm

namespace Noble

variable {K : Type} [Field K]

open LinearMap

private theorem corner {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f e : End K V) (idem : e * e = e) (one : finrank K (LinearMap.range e) = 1) :
    e * f * e = trace K V (e * f) • e := by
  obtain ⟨v,_,span⟩ := finrank_eq_one_iff'.mp one
  have line x : ∃ c : K, c • v.val = e x := by
    obtain ⟨c,h⟩ := span ⟨e x, x,rfl⟩
    exact ⟨_,congrArg Subtype.val h⟩
  obtain ⟨c,h⟩ := line (f v.val)
  have k : e * f * e = c • e := by
    ext x
    obtain ⟨d,t⟩ := line x
    rw [End.mul_apply,End.mul_apply,LinearMap.smul_apply,← t,map_smul,map_smul,← h,smul_comm]
  have tr := trace_mul_comm K (e * f) e
  rw [k, map_smul, trace_idem idem,one,Nat.cast_one,smul_eq_mul,mul_one,
    ← mul_assoc,idem] at tr
  rwa [← tr]

variable (N : Noble K q) (S : Strings q)

/-- Whittaker values (normalize by q for value 1 at identity). -/
def glyph (g : G q) : K := trace K N.V (whistle N.r * N.r g)

theorem glyph_bite (g) : N.glyph g = bite (fun x => N.χ (x * g)) := by
  simp [glyph,whistle,bite,sum_mul,sub_mul,χ,Representation.character]

variable [CharZero K] [IsAlgClosed K]
include S

theorem glyph_eq (g) : N.glyph g = Polynomial.aeval (N.point S) (S.dyes K g) := by
  rw [glyph_bite, S.dyes_eval K]

theorem sandwich (g) : whistle N.r * N.r g * whistle N.r = N.glyph g • whistle N.r := by
  rw [glyph,N.whistle_eq,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
    corner _ _ N.idem (N.rank_one S),map_smul]
  rw [smul_eq_mul]
  simp only [smul_smul]
  congr 1
  ring

theorem echo : Echo N.glyph where
  one := by
    rw [glyph,map_one,mul_one,N.whistle_eq,map_smul,trace_idem N.idem,
      show finrank K (LinearMap.range N.e) = 1 from N.rank_one S,Nat.cast_one,smul_eq_mul,mul_one]
  scalar' g s := by rw [glyph,map_mul N.r,N.plain,mul_one]; rfl
  mult g h := by
    have k : bite (fun x => N.r (g * x * h)) = N.r g * whistle N.r * N.r h := by
      simp [whistle,bite,mul_sum,sum_mul,mul_sub,sub_mul]
    simp only [glyph]
    have l : bite (fun x => whistle N.r * N.r (g * x * h)) =
        whistle N.r * bite (fun x => N.r (g * x * h)) := by
      simp [bite,mul_sum,mul_sub]
    rw [← map_bite (trace K N.V),l,k, ← mul_assoc, ← mul_assoc,
      N.sandwich S,smul_mul_assoc,map_smul]
    rfl

omit S [CharZero K] [IsAlgClosed K] in
private theorem whistle_χ (g h) :
    whistle (rightRep K) ((rightRep K) g N.χ) h = N.glyph (g * h) := by
  have e (x) : N.χ (h * x * g) = N.χ (x * (g * h)) := by
    rw [mul_assoc]
    exact (N.r.char_mul_comm ..).trans (by rw [mul_assoc])
  rw [glyph_bite, whistle_apply,bite,bite,Finset.sum_apply]
  exact sum_congr rfl fun _ _ => congrArg₂ (· - ·) (e _) (e _)

theorem glyph_detect (M : Noble K q) (h : N.glyph = M.glyph) :
    N.point S = M.point S := by
  have f : Flat (rightRep K) (N.χ - M.χ) := by
    refine flat_of_silent _ (isUnit_iff_ne_zero.mpr (NeZero.ne _)) (fun g => ?_)
    ext
    rw [map_sub,map_sub,Pi.sub_apply,whistle_χ,whistle_χ,h,sub_self]; rfl
  obtain ⟨s,e⟩ := S.det_B
  let g := S.D * scalar s
  have k : det (S.B⁻¹ * g) = 1 := by simp [g,Strings.D,e]
  have w : N.χ g - M.χ g = N.χ S.B - M.χ S.B := by
    have z := congrFun (f _ k) S.B
    change (N.χ - M.χ) (S.B * (S.B⁻¹ * g)) = _ at z
    rw [mul_inv_cancel_left] at z
    exact z
  unfold g at w
  rw [N.central.scalar', M.central.scalar'] at w
  have a := N.difference S 1
  have b := M.difference S 1
  simp only [pow_one] at a b
  unfold point
  linear_combination w - a + b

end Noble
end OAI.NumberTheory.RankCircuits.XL.DL
