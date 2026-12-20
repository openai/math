module

public import OAI.NumberTheory.RankCircuits.Spindle.Base
import OAI.NumberTheory.RankCircuits.Place.Uniformizer

public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spindle

open IsLocalRing Polynomial

private def center (p : Nat.Primes) (f : ℕ+) : Ideal (Base p f)[X] :=
  (maximalIdeal _).comap constantCoeff

private instance (p : Nat.Primes) (f : ℕ+) : (center p f).IsPrime :=
  inferInstanceAs (((maximalIdeal _).comap constantCoeff).IsPrime)

def Surface (p : Nat.Primes) (f : ℕ+) := Localization.AtPrime (center p f)

namespace Surface

variable {p : Nat.Primes} {f : ℕ+}

local notation "B" => Base p f
local notation "R" => Surface p f
local notation "S" => Ideal.primeCompl (center p f)

@[no_expose] instance : CommRing R := inferInstanceAs (CommRing (Localization S))
instance : IsDomain R := inferInstanceAs (IsDomain (Localization S))
instance : IsLocalRing R := inferInstanceAs (IsLocalRing (Localization S))
instance : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing (Localization S))


private local instance : Algebra B[X] R := inferInstanceAs (Algebra B[X] (Localization S))
private local instance : IsLocalization S R := inferInstanceAs (IsLocalization S (Localization S))

def inB : B →+* R := (algebraMap B[X] R).comp C
def u : R := algebraMap B[X] R X

private lemma coeff_unit (y : S) : IsUnit (constantCoeff y.val) :=
  notMem_maximalIdeal.mp y.prop

def con : R →+* B := IsLocalization.lift coeff_unit

private lemma con_map (x : B[X]) : con (algebraMap B[X] R x) = constantCoeff x :=
  IsLocalization.lift_eq ..

@[simp] lemma con_inB (x : B) : con (inB x) = x := by simp [inB,con_map]
@[simp] lemma con_u : con (u : R) = 0 := by simp [u,con_map]


lemma u_dvd (x : R) : u ∣ x ↔ con x = 0 := by
  constructor
  · rintro ⟨_,rfl⟩; simp
  intro h
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj S x
  apply (IsLocalization.map_units R b).dvd_mul_right.mp
  rw [e]
  apply _root_.map_dvd
  apply X_dvd_iff.mpr
  change constantCoeff a = _
  rw [← con_map,← e,map_mul,h,zero_mul]

lemma u_prime : Prime (u : R) := by
  have inj := IsLocalization.injective R (center p f).primeCompl_le_nonZeroDivisors
  refine ⟨(map_ne_zero_iff _ inj).mpr X_ne_zero, fun h => (h.map con).ne_zero con_u, ?_⟩
  intro a b; simp [u_dvd]

lemma p_prime : Prime (p.val : R) := by
  apply (Ideal.span_singleton_prime ?_).mp
  · have hp : Prime (p.val : B[X]) := by simpa using prime_C_iff.mpr (Base.p_prime (p:=p) (f:=f))
    have h := IsLocalization.isPrime_of_isPrime_disjoint S R _
      ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
    rw [Ideal.map_span,Set.image_singleton,map_natCast] at h
    apply h
    rw [Set.disjoint_left]
    intro x hx hm
    apply hx
    have : (p.val : B[X]) ∈ center p f := by
      apply Ideal.mem_comap.mpr
      rw [map_natCast]
      exact Base.p_not_unit
    exact (Ideal.span_singleton_le_iff_mem _).mpr this hm
  · intro h; apply (Base.p_prime (p:=p) (f:=f)).ne_zero; rw [← map_natCast con,h,map_zero]


lemma u_ndvd : ¬ u ∣ (p.val : R) := by
  rw [u_dvd,map_natCast]; exact Base.p_prime.ne_zero

lemma p_ndvd : ¬ (p.val : R) ∣ u :=
  mt (p_prime.irreducible.dvd_symm u_prime.irreducible) u_ndvd

lemma unit (x : R) : IsUnit x ↔ IsUnit (con x) := by
  refine ⟨fun h => h.map _, fun h => notMem_maximalIdeal.mp (fun hm => ?_)⟩
  apply notMem_maximalIdeal.mpr (h.map inB)
  obtain ⟨b,e⟩ := (u_dvd (inB (con x) - x)).mpr (by simp)
  rw [sub_eq_iff_eq_add.mp e]
  exact add_mem (Ideal.mul_mem_right _ _ u_prime.not_isUnit) hm

lemma maximal : maximalIdeal R = Ideal.span {(p.val : R), u} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro x hx
    obtain ⟨a,e⟩ := (Base.p_dvd (con x)).mpr (mt (unit x).mpr hx)
    obtain ⟨b,h⟩ := (u_dvd (x - (p.val : R) * inB a)).mpr (by simp [e])
    exact Ideal.mem_span_pair.mpr ⟨inB a,b,by rw [mul_comm b,← h]; ring⟩
  · rintro _ (rfl|h)
    · exact p_prime.not_isUnit
    rw [Set.mem_singleton_iff.mp h]
    exact u_prime.not_isUnit


lemma residue_card : 1 < Nat.card (R ⧸ maximalIdeal R) := by
  let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  have h (x : R ⧸ maximalIdeal R) : x ^ p.val ^ f.val = x := by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow,Ideal.Quotient.eq]
    apply mt (unit _).mp
    rw [map_sub,map_pow, ← Base.p_dvd]
    exact Base.mod_p _
  have := (powFixed_bound _ (one_lt_pow₀ p.prop.one_lt f.pos.ne') h).1
  exact Finite.one_lt_card

lemma exists_map (t : Ainf p) (ht : ‖W.ghost 0 t‖ < 1) :
    ∃ F : R →+* Ainf p, F u = t ∧ ∀ a, F (inB a) = Base.inc a := by
  let g := eval₂RingHom (Base.inc (f:=f)) t
  have h (y : S) : IsUnit (g y.val) := by
    let a := constantCoeff y.val
    have hC : g (C a) = Base.inc a := by simp [g]
    have hX : g X = t := by simp [g]
    have d : X ∣ (y.val - C a) :=
      X_dvd_iff.mpr (by change constantCoeff (y.val - C a) = _; simp [a])
    have d' := _root_.map_dvd g d
    rw [hX,map_sub,hC] at d'
    obtain ⟨b,e⟩ := d'
    rw [W.unit_ghost _ 0]
    have ha : ‖W.ghost 0 (Base.inc a)‖ = 1 :=
      (W.unit_ghost _ _).mp ((coeff_unit y).map _)


    rw [← ha]
    apply cp_norm_eq_of_sub_lt
    rw [ha,← map_sub,e,map_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (W.norm_ghost_le ..)).trans_lt ht
  refine ⟨IsLocalization.lift h, ?_, ?_⟩
  · rw [u,IsLocalization.lift_eq]; simp [g]
  · intro a; rw [inB,RingHom.comp_apply,IsLocalization.lift_eq]; simp [g]

end Surface

end OAI.NumberTheory.RankCircuits.Spindle
