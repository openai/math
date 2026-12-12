module

public import OAI.NumberTheory.Transcendence.Modularity.Galois.AbsIrr

/-!
# Recovering representations from traces in an odd residual column

Write c for complex conjugation. In an odd 2-dimensional representation over a
field, c−1 has rank ≤ 1, so write it u vᵀ. Thus functions

  tr(L_i g R_j (c−1)) = (vᵀ L_i) g (R_j u)

(L, R group ring elements) give matrix coefficients. This construction, with
fixed *integral* L,R chosen using the residual representation, recovers the
actual representation up to conjugacy over many algebras. The `Valid` identities
are useful for interpolation as they can be checked entirely polynomially.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local Matrix

open GR

/-- Integral recipe for recovering matrix coefficients. -/
structure Recover where
  sample : Ix → GQ
  left : Fin 2 → Ix → ℕ
  right : Fin 2 → Ix → ℕ

namespace Recover
variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]

section
variable (r : Recover)

def raw (t : GQ → A) (g : GQ) : Mat A :=
  Matrix.of fun i j ↦ ∑ a, (r.left i a : A) * ∑ b, (r.right j b : A) *
    (t (r.sample a * g * r.sample b * conjQ) - t (r.sample a * g * r.sample b))

def den (t : GQ → A) : A := (r.raw t 1).det

def num (t : GQ → A) (g : GQ) : Mat A := (r.raw t 1).adjugate * r.raw t g

lemma num_one (t : GQ → A) : r.num t 1 = r.den t • 1 :=
  adjugate_mul _

lemma map_raw (t : GQ → A) (f : A →+* B) (g : GQ) :
    f.mapMatrix (r.raw t g) = r.raw (f ∘ t) g := by
  ext
  simp [raw]

lemma map_den (t : GQ → A) (f : A →+* B) :
    f (r.den t) = r.den (f ∘ t) := by
  rw [den, den, ← map_raw]
  exact f.map_det _

lemma map_num (t : GQ → A) (f : A →+* B) (g : GQ) :
    f.mapMatrix (r.num t g) = r.num (f ∘ t) g := by
  rw [num, num, map_mul, f.map_adjugate, map_raw, map_raw]

lemma continuous_num [TopologicalSpace A] [IsTopologicalRing A] {t : GQ → A}
    (h : Continuous t) : Continuous (r.num t) := by
  unfold num raw
  apply continuous_const.mul
  apply continuous_matrix
  intro i j
  simp only [of_apply]
  fun_prop

structure Handles (ρ : GR GQ A) : Prop where
  den : r.den ρ.tr = 1
  num : ∀ g, r.num ρ.tr g = (ρ g).val

structure Valid (t d : GQ → A) : Prop where
  mul (g h) : r.num t g * r.num t h = r.den t • r.num t (g*h)
  tr (g) : trace (r.num t g) = r.den t * t g
  det (g) : (r.num t g).det = r.den t ^ 2 * d g

inductive Test
  | mul (g h : GQ) (i j : Fin 2)
  | tr (g : GQ)
  | det (g : GQ)

def error (t d : GQ → A) : Test → A
  | .mul g h i j => (r.num t g * r.num t h) i j - r.den t * r.num t (g*h) i j
  | .tr g => trace (r.num t g) - r.den t * t g
  | .det g => (r.num t g).det - r.den t ^ 2 * d g

lemma map_error (t d : GQ → A) (f : A →+* B) (k : Test) :
    f (r.error t d k) = r.error (f ∘ t) (f ∘ d) k := by
  cases k with
  | mul g h i j =>
      rw [error, error, map_sub, map_mul, map_den, ← map_num, ← map_num, ← map_num, ← map_mul]
      rfl
  | tr g =>
      rw [error, error, map_sub, map_mul, map_den, ← map_num]
      simp [trace]
  | det g =>
      rw [error, error, map_sub, f.map_det, map_mul, map_pow, map_den, map_num]
      rfl

lemma valid_iff (t d : GQ → A) : r.Valid t d ↔ ∀ k, r.error t d k = 0 := by
  constructor
  · rintro h (_|_|_)
    · rw [error, h.mul, Matrix.smul_apply, smul_eq_mul, sub_self]
    · rw [error, h.tr, sub_self]
    · rw [error, h.det, sub_self]
  · intro h
    exact ⟨fun g k ↦ Matrix.ext fun i j ↦ sub_eq_zero.mp (h (.mul g k i j)),
      fun g ↦ sub_eq_zero.mp (h (.tr g)), fun g ↦ sub_eq_zero.mp (h (.det g))⟩

end

section
variable {r : Recover} {t d : GQ → A}

lemma Handles.map {ρ : GR GQ A} (h : r.Handles ρ) (f : A →+* B) :
    r.Handles (ρ.map f) := by
  have he : (ρ.map f).tr = f ∘ ρ.tr := funext fun _ ↦ tr_map ..
  exact ⟨by rw [he, ← map_den, h.den, map_one],
    fun g ↦ by rw [he, ← map_num, h.num, map_apply_val]⟩

lemma Valid.error_eq_zero (h : r.Valid t d) : ∀ k, r.error t d k = 0 :=
  (valid_iff ..).mp h

lemma Valid.map (h : r.Valid t d) (f : A →+* B) : r.Valid (f ∘ t) (f ∘ d) :=
  (valid_iff ..).mpr fun _ ↦ by rw [← map_error, h.error_eq_zero, map_zero]

lemma Valid.of_map (f : A →+* B) (hf : Function.Injective f)
    (h : r.Valid (f ∘ t) (f ∘ d)) : r.Valid t d :=
  (valid_iff ..).mpr fun _ ↦ hf (by rw [map_error, h.error_eq_zero, map_zero])

lemma Valid.of_family {I : Type*} {R : I → Type*} [∀ i, CommRing (R i)] (f : ∀ i, A →+* R i)
    (hf : ∀ a, (∀ i, f i a = 0) → a = 0)
    (h : ∀ i, r.Valid (f i ∘ t) (f i ∘ d)) : r.Valid t d :=
  (valid_iff ..).mpr fun _ ↦ hf _ fun i ↦ by rw [map_error, (h i).error_eq_zero]

lemma Valid.exists_rep (h : r.Valid t d) (hu : IsUnit (r.den t)) :
    ∃ σ : GR GQ A, σ.tr = t ∧ (∀ g, (σ.det g).val = d g) ∧
      ∀ g, r.num t g = r.den t • (σ g).val := by
  let a := hu.unit⁻¹.val
  have ha : a * r.den t = 1 := hu.unit.inv_mul
  let m g := a • r.num t g
  have hm1 : m 1 = 1 := by
    dsimp only [m]
    rw [num_one, smul_smul, ha, one_smul]
  have hm g k : m (g*k) = m g * m k := by
    dsimp only [m]
    rw [smul_mul_assoc, mul_smul_comm, h.mul, smul_smul a (r.den _), ha, one_smul]
  obtain ⟨σ,hσ⟩ := exists_of_mul _ hm1 hm
  refine ⟨σ, funext fun g ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
  · rw [GR.tr, hσ]
    dsimp only [m]
    rw [trace_smul, h.tr, smul_eq_mul, ← mul_assoc, ha, one_mul]
  · rw [GR.det_apply, hσ]
    dsimp only [m]
    rw [det_smul, Fintype.card_fin, h.det, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
  · rw [hσ]
    dsimp only [m]
    rw [smul_smul, mul_comm, ha, one_smul]

lemma Valid.exists_lift (h : r.Valid t d) {ρ : GR GQ B} (hh : r.Handles ρ)
    (f : A →+* B) [IsLocalHom f] (he : f ∘ t = ρ.tr) :
    ∃ σ : GR GQ A, σ.tr = t ∧ (∀ g, (σ.det g).val = d g) ∧ σ.map f = ρ := by
  have hd : f (r.den t) = 1 := by rw [map_den, he, hh.den]
  obtain ⟨σ,ht,hd',hs⟩ := h.exists_rep (by rw [← isUnit_map_iff f, hd]; exact isUnit_one)
  refine ⟨σ,ht,hd',MonoidHom.ext fun g ↦ Units.ext ?_⟩
  rw [map_apply_val, ← hh.num, ← he, ← map_num, hs]
  exact Matrix.ext fun i j ↦ by simp [hd]

end

section raw

private def act (σ : GR GQ A) (s : Ix → GQ) (v : Ix → ℕ) : Mat A :=
  σ.combine s (fun i ↦ (v i : A))

private lemma raw_eq (r : Recover) (σ : GR GQ A) (g : GQ) (i j : Fin 2) :
    r.raw σ.tr g i j = trace
      (act σ r.sample (r.left i) * (σ g).val * act σ r.sample (r.right j)
        * ((σ conjQ).val - 1)) := by
  simp_rw [raw, of_apply, GR.tr, map_mul, Units.val_mul, act, combine_apply, Finset.sum_mul,
    trace_sum]
  simp_rw [smul_mul_assoc, trace_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, trace_sum, trace_smul, mul_sub, trace_sub, mul_one, smul_eq_mul]
  simp_rw [Finset.mul_sum, mul_sub]

lemma exists_handles {p : Nat.Primes} (ρ : Res p) (hr : ρ.AbsIrr) (hc : ρ conjQ ≠ 1) :
    ∃ r : Recover, r.Handles ρ := by
  obtain ⟨s,hs⟩ := hr.exists_frame
  have hv : Function.Surjective (act ρ s) := by
    intro m
    obtain ⟨v,hv⟩ := hs.bijective_combine.2 m
    exact ⟨fun i ↦ (v i).val, by simpa only [act, ZMod.natCast_zmod_val]⟩
  obtain ⟨b,a,hba⟩ : ∃ b a, ((ρ conjQ).val - 1) b a ≠ 0 := by
    by_contra! h
    exact hc (Units.ext (sub_eq_zero.mp (Matrix.ext h)))
  choose l hl using fun i ↦ hv (single a i 1)
  choose r hr' using fun j ↦ hv (single j b (((ρ conjQ).val - 1) b a)⁻¹)
  let q : Recover := ⟨s,l,r⟩
  have he (g) : q.raw ρ.tr g = (ρ g).val := by
    refine Matrix.ext fun i j ↦ ?_
    rw [raw_eq]
    dsimp only [q]
    rw [hl, hr', single_mul_mul_single, trace_single_mul, smul_eq_mul, one_mul,
      mul_assoc, inv_mul_cancel₀ hba, mul_one]
  refine ⟨q, ?_, fun g ↦ ?_⟩
  · simp [den, he]
  · simp [num, he]

lemma exists_factor (r : Recover) (σ : GR GQ A) (u v : Fin 2 → A)
    (h : (σ conjQ).val - 1 = vecMulVec u v) :
    ∃ L R : Mat A, ∀ g, r.raw σ.tr g = L * (σ g).val * R := by
  let L := Matrix.of fun i ↦ v ᵥ* act σ r.sample (r.left i)
  let R := (Matrix.of fun j ↦ act σ r.sample (r.right j) *ᵥ u).transpose
  refine ⟨L,R,fun g ↦ Matrix.ext fun i j ↦ ?_⟩
  rw [raw_eq, h, mul_vecMulVec, trace_vecMulVec, dotProduct_comm, ← mulVec_mulVec,
    dotProduct_mulVec, ← vecMul_vecMul]
  rfl

end raw

section
variable (r : Recover) (σ : GR GQ A) (L R : Mat A)
    (h : ∀ g, r.raw σ.tr g = L * (σ g).val * R)
include h

lemma factor_den : r.den σ.tr = L.det * R.det := by
  simp [den, h]

lemma factor_num (g) :
    r.num σ.tr g = L.det • (R.adjugate * (σ g).val * R) := by
  rw [num, h, h, map_one, Units.val_one, mul_one, adjugate_mul_distrib, mul_assoc,
    ← mul_assoc L.adjugate, ← mul_assoc L.adjugate, adjugate_mul, smul_mul_assoc, one_mul,
    smul_mul_assoc, mul_smul_comm, mul_assoc]

lemma valid_of_factor : r.Valid σ.tr (fun g ↦ (σ.det g).val) := by
  constructor
  · intro g k
    rw [factor_den _ _ _ _ h]
    simp_rw [factor_num _ _ _ _ h]
    rw [smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [show R * (R.adjugate * (σ k).val * R) = R.det • ((σ k).val * R) by
      rw [← mul_assoc, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul, smul_mul_assoc]]
    rw [mul_smul_comm]
    simp only [map_mul, Units.val_mul, mul_assoc, smul_smul]
    congr 1
    ring
  · intro g
    rw [factor_den _ _ _ _ h, factor_num _ _ _ _ h, trace_smul, trace_mul_comm, ← mul_assoc,
      mul_adjugate, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    rfl
  · intro g
    rw [factor_den _ _ _ _ h, factor_num _ _ _ _ h, GR.det_apply, det_smul, det_mul, det_mul,
      det_adjugate, Fintype.card_fin]
    ring

lemma exists_change_of_factor (hu : IsUnit (r.den σ.tr)) :
    ∃ s, ∀ g, r.num σ.tr g = r.den σ.tr • (σ.change s g).val := by
  rw [factor_den _ _ _ _ h] at hu
  let w := ((isUnit_iff_isUnit_det R).mpr (isUnit_of_mul_isUnit_right hu)).unit
  have hw : R.adjugate = R.det • w⁻¹.val := by
    calc
      _ = R.adjugate * w.val * w⁻¹.val := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by change R.adjugate * R * _ = _; rw [adjugate_mul, smul_mul_assoc, one_mul]
  refine ⟨w⁻¹, fun g ↦ ?_⟩
  rw [factor_den _ _ _ _ h, factor_num _ _ _ _ h, hw, smul_mul_assoc, smul_mul_assoc, smul_smul,
    change_apply, inv_inv]
  rfl

end

lemma det_sub_one_conj (σ : GR GQ A) (h : σ.det conjQ = -1) :
    ((σ conjQ).val - 1).det = 0 := by
  let m := (σ conjQ).val
  have hs : m * m = 1 := by
    unfold m
    rw [← Units.val_mul, ← map_mul, conjQ_mul_self, map_one, Units.val_one]
  have hd : m.det = -1 := congrArg Units.val h
  have ha : m.adjugate = -m := by
    calc
      _ = m.adjugate * m * m := by rw [mul_assoc, hs, mul_one]
      _ = _ := by rw [adjugate_mul, hd, neg_one_smul, neg_mul, one_mul]
  rw [adjugate_fin_two] at ha
  have ht : m 1 1 = -m 0 0 := congrArg (fun x : Mat A ↦ x 0 0) ha
  change (m-1).det = _
  rw [det_fin_two] at hd ⊢
  simp only [Matrix.sub_apply, Matrix.one_apply]
  norm_num
  linear_combination hd - ht

private lemma cross_minor (m : Mat A) (hm : m.det = 0) (i j a b : Fin 2) :
    m i j * m a b = m i b * m a j := by
  rw [det_fin_two] at hm
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp <;> first | exact mul_comm _ _ | linear_combination hm | linear_combination (-hm)

lemma rank_one_of_pivot (m : Mat A) (hm : m.det = 0) {a b : Fin 2} (hu : IsUnit (m a b)) :
    ∃ u v, m = vecMulVec u v := by
  refine ⟨fun i ↦ m i b, fun j ↦ m a j * hu.unit⁻¹.val, Matrix.ext fun i j ↦ ?_⟩
  change _ = m i b * (m a j * _)
  rw [← mul_assoc, ← cross_minor m hm i j a b, mul_assoc]
  have : m a b * hu.unit⁻¹.val = 1 := hu.unit.mul_inv
  rw [this, mul_one]

lemma rank_one_field (m : Mat K) (hm : m.det = 0) :
    ∃ u v, m = vecMulVec u v := by
  by_cases h : ∃ i j, m i j ≠ 0
  · obtain ⟨i,j,hij⟩ := h
    exact rank_one_of_pivot m hm (isUnit_iff_ne_zero.mpr hij)
  push Not at h
  exact ⟨0,0,Matrix.ext fun i j ↦ by simp [h]⟩

lemma valid_field (r : Recover) (σ : GR GQ K) (h : σ.det conjQ = -1) :
    r.Valid σ.tr (fun g ↦ (σ.det g).val) := by
  obtain ⟨u,v,he⟩ := rank_one_field _ (det_sub_one_conj _ h)
  obtain ⟨L,R,hf⟩ := r.exists_factor σ u v he
  exact r.valid_of_factor σ _ _ hf

lemma exists_change (r : Recover) (σ : GR GQ K) (h : σ.det conjQ = -1)
    (hu : IsUnit (r.den σ.tr)) :
    ∃ s, ∀ g, r.num σ.tr g = r.den σ.tr • (σ.change s g).val := by
  obtain ⟨u,v,he⟩ := rank_one_field _ (det_sub_one_conj _ h)
  obtain ⟨L,R,hf⟩ := r.exists_factor σ u v he
  exact r.exists_change_of_factor σ _ _ hf hu

lemma valid [IsDomain A] (r : Recover) (σ : GR GQ A) (h : σ.det conjQ = -1) :
    r.Valid σ.tr (fun g ↦ (σ.det g).val) := by
  let f := algebraMap A (FractionRing A)
  apply Valid.of_map f (IsFractionRing.injective ..)
  have ht : f ∘ σ.tr = (σ.map f).tr := funext fun g ↦ (tr_map ..).symm
  have hd : f ∘ (fun g ↦ (σ.det g).val) = fun g ↦ ((σ.map f).det g).val := by
    ext; rw [GR.det_map]; rfl
  rw [ht, hd]
  apply valid_field
  rw [GR.det_map, h]
  exact Units.ext (show f (-1) = -1 by simp)

end Recover
end OAI.NumberTheory.Transcendence.Modularity
