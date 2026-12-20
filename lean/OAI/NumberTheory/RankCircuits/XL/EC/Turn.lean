module

public import OAI.NumberTheory.RankCircuits.XL.EC.Cusp
public import OAI.NumberTheory.RankCircuits.XL.EC.Harbor
public import OAI.NumberTheory.RankCircuits.XL.EC.Luminous
public import OAI.NumberTheory.RankCircuits.XL.EC.Ballast

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Turn
open Polynomial Halcyon _root_.OAI.NumberTheory.RankCircuits.XL.EC.Star

variable (A B : ℚ[X])

def spume : ℚ[X][X] := X^3 - C (shock A B)
def crest : ℚ[X][X] :=
  X^4 + (C (18*A) * X^2 + C (108*B)*X - C (27*A^2))

variable {R : Type} [CommRing R] [Algebra ℚ R]

lemma ahead (t : R) :
    sail (spume A B) t = X^3 - C (shock (aeval t A) (aeval t B)) := by
  simp [sail,spume,shock,map_ofNat]

lemma astern (t : R) :
    sail (crest A B) t =
      X^4 + (C (18*aeval t A) * X^2 + C (108*aeval t B)*X - C (27*(aeval t A)^2)) := by
  simp [sail,crest,map_ofNat]

lemma splash (t y : R) :
    (sail (crest A B) t).eval (3*y) = 27*psi (aeval t A) (aeval t B) y := by
  rw [astern]
  simp [psi]
  ring

variable {A B}
  (n : shock (A.eval 0) (B.eval 0) ≠ 0)
include n

lemma calm (k : Type) [Field k] [Algebra ℚ k] :
    shock (aeval (0:k) A) (aeval 0 B) ≠ 0 := by
  rw [← map_zero (algebraMap ℚ k),
    aeval_algebraMap_apply,aeval_algebraMap_apply,←map_shock]
  exact (algebraMap ℚ k).injective.ne (by simpa)

lemma first (m : Meridian A B) : Forecast (spume A B) where
  monic := monic_X_pow_sub_C _ (by decide)
  simple := by
    intro k _ _ z
    have hn := calm n k
    have := (RingHom.charZero_iff (algebraMap ℚ k).injective).mp inferInstance
    rw [ahead]
    simp
    intro h
    constructor <;> kron_ideal [hn,h]
  obstruct := by
    intro K _ _ _ p
    rw [ahead,aeval_X_left_eq_map,aeval_X_left_eq_map,eval_sub,eval_C,eval_pow,eval_X]
    obtain ⟨t⟩ := m K
    exact sub_ne_zero.mpr (t.no_cube p)

lemma second (m : Meridian A B) : Forecast (crest A B) where
  monic := by
    apply monic_X_pow_add
    compute_degree!
  simple := by
    intro k _ _ z
    have hn := calm n k
    have := (RingHom.charZero_iff (algebraMap ℚ k).injective).mp inferInstance
    rw [astern]
    simp [derivative_pow]
    intro h
    unfold shock at hn
    kron_ideal [hn,h]
  obstruct := by
    intro K _ _ _ p
    have : IsUnit (3 : K[X]) := by
      simpa [map_ofNat] using ((isUnit_iff_ne_zero.mpr (show (3:K) ≠ 0 by norm_num)).map C)
    obtain ⟨y,e⟩ := this.dvd (a := p)
    rw [e,splash,aeval_X_left_eq_map,aeval_X_left_eq_map]
    obtain ⟨t⟩ := m K
    exact mul_ne_zero (by norm_num) (t.no_flex _)

end Turn

open Turn _root_.OAI.NumberTheory.RankCircuits.XL.EC.Star Reef

theorem spinnaker [Geometry] [Ledge] : Spinnaker where
  light := by
    intro E _ _ h k F _ _ l
    exact luminous h k l
  turn := by
    intro E _ _ V hv
    obtain ⟨A,B,a,b,m⟩ := compass E
    have n : shock (A.eval 0) (B.eval 0) ≠ 0 := by
      rw [a,b,shock,← E.Δ_of_isShortNF]
      exact edisc E
    obtain ⟨t,ht,kt⟩ := Halcyon.two (first n m) (second n m)
    let D := short (A.eval t) (B.eval t)
    have dry (y : ℚ) : y^3 ≠ D.Δ := by
      rw [D.Δ_of_isShortNF]
      specialize ht y
      rw [ahead] at ht
      change y^3 ≠ shock (A.eval t) (B.eval t)
      simpa [sub_eq_zero] using ht
    have : D.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by simpa using (dry 0).symm)⟩
    refine ⟨D,inferInstance,inferInstance,?_,Harbor.ferry m (Harbor.pier a b) hv
      (Harbor.pier (s := t) rfl rfl)⟩
    by_contra no
    rcases Catch.three_cases no with ⟨s,hs⟩ | ⟨x,hx⟩
    · exact dry _ hs
    · apply kt (3*x)
      rw [splash]
      change psi (A.eval t) (B.eval t) x = 0 at hx
      simp [hx]
