module

public import OAI.NumberTheory.RankCircuits.Spindle.Surface
import Mathlib.RingTheory.Filtration

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spindle

open Surface IsLocalRing

variable {p : Nat.Primes} {f : ℕ+}
local notation "R" => Surface p f

structure Strand (ζ : R →+* Cp p) (ξ : R) : Prop where
  zero : ζ ξ = 0
  bound (x) : ‖ζ x‖ ≤ 1
  lt : ‖ζ u‖ < 1
  pos : 0 < ‖ζ u‖
  mass : ∃ i, ‖Base.age i (con ξ)‖ = ‖(p.val : Cp p)‖

namespace Strand

variable {ζ : Surface p f →+* Cp p} {ξ : Surface p f} (H : Strand ζ ξ)
include H

omit H in
lemma p_lt : ‖(p.val : Cp p)‖ < 1 := by
  rw [cp_norm_p]; exact inv_lt_one_of_one_lt₀ (W.q_gt p)

lemma pivot : ∃ a, IsUnit a ∧ con ξ = (p.val : Base p f) * a := by
  obtain ⟨i,hi⟩ := H.mass
  obtain ⟨a,e⟩ := (Base.p_dvd (con ξ)).mpr
    (mt (Base.unit _ i).mp (hi.trans_lt p_lt).ne)


  rw [e,map_mul,map_natCast,norm_mul] at hi
  exact ⟨a,(Base.unit _ i).mpr ((mul_eq_left₀ (norm_ne_zero_iff.mpr
    (W.p_unit p).ne_zero)).mp hi),e⟩

lemma regular : IsRegular ξ := by
  rw [isRegular_iff_ne_zero]
  rintro rfl
  obtain ⟨a,u,e⟩ := H.pivot
  exact mul_ne_zero Base.p_prime.ne_zero u.ne_zero (by rw [← e,map_zero])

lemma nonunit : ¬ IsUnit ξ := fun h => (h.map ζ).ne_zero H.zero

lemma peel (x : R) (hx : ¬ IsUnit x) : ∃ a b, x = u * a + ξ * b := by
  obtain ⟨y,hy,e⟩ := H.pivot
  obtain ⟨c,h⟩ : con ξ ∣ con x := by
    rw [e, ← hy.dvd_mul_right]
    apply mul_dvd_mul_right
    exact (Base.p_dvd _).mpr (mt (unit x).mpr hx)
  obtain ⟨a,ha⟩ := (u_dvd (x - ξ * inB c)).mpr (by simp [h])
  exact ⟨a,inB c,sub_eq_iff_eq_add.mp ha⟩


lemma form (x : R) (hx : ¬ ξ ∣ x) :
    ∃ (n : ℕ) (a : R), IsUnit a ∧ ξ ∣ x - u^n * a := by
  let S := R ⧸ Ideal.span {ξ}
  let π : R →+* S := Ideal.Quotient.mk _
  have hn : π x ≠ 0 := by
    rwa [Ne,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  have : Nontrivial S := ⟨_,_,hn⟩
  have : IsLocalRing S := .of_surjective' π Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective π Ideal.Quotient.mk_surjective
  have hu : Ideal.span {π u} ≠ ⊤ := by
    rw [Ne,Ideal.span_singleton_eq_top,isUnit_map_iff]
    exact u_prime.not_isUnit
  have hh : ¬ ∀ n : ℕ, (π u)^n ∣ π x := by
    intro d
    apply hn
    rw [← Ideal.mem_bot,← Ideal.iInf_pow_eq_bot_of_isLocalRing _ hu,Ideal.mem_iInf]
    intro n
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact d n


  have hd (z : S) (hz : ¬ IsUnit z) : π u ∣ z := by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a,b,rfl⟩ := H.peel y (mt (isUnit_map_iff π y).mpr hz)
    have h0 : π ξ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
    change π u ∣ π _
    simp [h0]
  obtain ⟨n,z,hz,e⟩ := factor _ _ hh hd
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨n,a,(isUnit_map_iff π _).mp hz,Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq.mp (show π x = π _ from by rw [map_mul,map_pow]; exact e))⟩

lemma kills {x} (h : ξ ∣ x) : ζ x = 0 := by
  obtain ⟨_,rfl⟩ := h
  rw [map_mul,H.zero,zero_mul]

lemma dvd (x : R) : ξ ∣ x ↔ ζ x = 0 := by
  refine ⟨H.kills,fun h => ?_⟩
  by_contra hn
  obtain ⟨n,a,ha,e⟩ := H.form x hn
  have e' := H.kills e
  rw [map_sub,sub_eq_zero,h,map_mul,map_pow] at e'
  exact mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp H.pos)) (ha.map _).ne_zero e'.symm


lemma unit_norm (x : R) : IsUnit x ↔ ‖ζ x‖ = 1 := by
  constructor
  · intro h
    obtain ⟨y,e⟩ := h.exists_right_inv
    refine (H.bound x).antisymm ?_
    rw [← norm_one (α := Cp p),← map_one ζ, ← e,map_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (H.bound _)
  · intro h
    by_contra hn
    obtain ⟨a,b,rfl⟩ := H.peel x hn
    rw [map_add,map_mul,map_mul,H.zero,zero_mul,add_zero,norm_mul] at h
    exact ((mul_le_of_le_one_right H.pos.le (H.bound a)).trans_lt H.lt).ne h

lemma normalized (x : R) (hx : ζ x ≠ 0) :
    ∃ (n : ℕ) (a : R), IsUnit a ∧ ζ x = ζ u ^ n * ζ a := by
  obtain ⟨n,a,ha,e⟩ := H.form x (mt H.kills hx)
  rw [H.dvd,map_sub,map_mul,map_pow,sub_eq_zero] at e
  exact ⟨n,a,ha,e⟩

lemma equation (e : ℕ) (he : e ≠ 0) (hv : ‖ζ u‖^e = ‖(p.val:Cp p)‖) :
    ∃ a b : R, IsUnit a ∧ IsUnit b ∧ ξ = (p.val:R) * a - u^e * b := by
  obtain ⟨n,c,hc,h⟩ := H.normalized (p.val:R) (by simpa using (W.p_unit p).ne_zero)
  have en := congrArg norm h
  rw [norm_mul,norm_pow,(H.unit_norm _).mp hc,mul_one,map_natCast,← hv] at en


  obtain rfl := (pow_right_strictAnti₀ H.pos H.lt).injective en.symm
  obtain ⟨d,hd⟩ : ξ ∣ (p.val:R) - u^n * c :=
    (H.dvd _).mpr (by rw [map_sub,h,map_mul,map_pow,sub_self])
  have g := congrArg con hd
  obtain ⟨y,-,hy⟩ := H.pivot
  rw [map_sub,map_natCast,map_mul,map_pow,con_u,zero_pow he,zero_mul,sub_zero,map_mul,hy,mul_assoc] at g
  have du : IsUnit d := (unit _).mpr (isUnit_of_dvd_one ⟨y,mul_left_cancel₀
    Base.p_prime.ne_zero (by rw [mul_one,mul_comm (con d) y]; exact g)⟩)
  obtain ⟨a,ea⟩ := du.exists_right_inv
  have ha := isUnit_of_dvd_one (show a ∣ 1 from ea ▸ dvd_mul_left ..)
  exact ⟨a,c*a,ha,hc.mul ha,by rw [← mul_assoc,← sub_mul,hd,mul_assoc,ea,mul_one]⟩

lemma quotient (x y : R) (h : ‖ζ x‖ ≤ ‖ζ y‖) : ζ x / ζ y ∈ ζ.range := by
  by_cases hx : ζ x = 0
  · simp [hx]
  have hy := norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le h)
  obtain ⟨m,a,ha,ea⟩ := H.normalized x hx
  obtain ⟨n,b,hb,eb⟩ := H.normalized y hy
  rw [ea,eb,norm_mul,norm_mul,norm_pow,norm_pow,
    (H.unit_norm _).mp ha,(H.unit_norm _).mp hb,mul_one,mul_one] at h


  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ m from le_of_not_gt
    (fun e => (pow_right_strictAnti₀ H.pos H.lt e).not_ge h))
  obtain ⟨c,e⟩ := hb.exists_right_inv
  have hz : ζ b * ζ c = 1 := by rw [← map_mul,e,map_one]
  refine ⟨u^k * a * c,(eq_div_iff hy).mpr ?_⟩
  rw [ea,eb,map_mul,map_mul,map_pow,pow_add]
  linear_combination (ζ u)^n * (ζ u)^k * ζ a * hz

open IntermediateField

lemma lifts {K : Type} [Field K] [NumberField K] (v : FinEmb K p)
    (t : K) (ht : ℚ⟮t⟯ = ⊤) (h : v t ∈ ζ.range)
    (x : K) (hx : ‖v x‖ ≤ 1) : v x ∈ ζ.range := by
  let L := Subfield.closure (ζ.range : Set (Cp p))
  let I : IntermediateField ℚ K :=
    (L.comap v).toIntermediateField (by intro q; simp)
  have h' : v x ∈ L := by
    change x ∈ I
    exact (ht ▸ adjoin_simple_le_iff.mpr (show t ∈ I from Subfield.subset_closure h) :
      (⊤ : IntermediateField ℚ K) ≤ I) (mem_top)
  rw [show L = Subfield.closure ↑ζ.range from rfl,
    Subfield.mem_closure_iff,Subring.closure_eq] at h'
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,e⟩ := h'
  rw [← e] at hx ⊢
  by_cases hb : ζ b = 0
  · simp [hb]
  rw [norm_div,div_le_one (norm_pos_iff.mpr hb)] at hx
  exact H.quotient _ _ hx

end Strand

end OAI.NumberTheory.RankCircuits.Spindle
