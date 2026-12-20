module

public import OAI.NumberTheory.RankCircuits.XL.EC.Astrolabe
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Star

open Polynomial

variable {K L : Type} [Field K] [Field L]

local prefix:max "∂" => derivative

def determinant (a b : K[X]) := a*∂b-b*∂a

structure Track (A B : K[X]) where
  a : K[X]
  b : K[X]
  straight : ∂(∂a) = 0
  level : ∂(∂b) = 0
  unit : IsUnit (determinant a b)
  h : H a b = -48*A
  g : G a b = 864*B

def Track.map {A B : K[X]} (t : Track A B) (f : K →+* L) :
    Track (A.map f) (B.map f) where
  a := t.a.map f
  b := t.b.map f
  straight := by rw [derivative_map,derivative_map,t.straight,Polynomial.map_zero]
  level := by rw [derivative_map,derivative_map,t.level,Polynomial.map_zero]
  unit := by
    unfold determinant
    rw [derivative_map,derivative_map,← Polynomial.map_mul,← Polynomial.map_mul,
      ← Polynomial.map_sub]
    exact t.unit.map (mapRingHom f)
  h := by
    simpa only [map_H,map_mul,map_neg,map_ofNat] using! congrArg (mapRingHom f) t.h
  g := by
    simpa only [map_G,map_mul,map_ofNat] using! congrArg (mapRingHom f) t.g

lemma polar (a b : K[X]) (ha : ∂(∂a) = 0) (hb : ∂(∂b) = 0) :
    12*D a b*∂(∂(D a b))-11*(∂(D a b))^2 =
      -11*(determinant a b)^2*H a b := by
  unfold D determinant H hForm
  simp [derivative_mul,derivative_pow,map_ofNat,ha,hb]
  kron_eq

private lemma helm (a b : K[X]) :
    12*D a b*∂(H a b)-20*∂(D a b)*H a b = 20*determinant a b*G a b := by
  unfold D determinant H hForm G gForm
  simp [derivative_mul,derivative_pow,map_ofNat]
  kron_eq

private lemma tiller (a b : K[X]) :
    12*D a b*∂(G a b)-30*∂(D a b)*G a b = 30*determinant a b*(H a b)^2 := by
  unfold D determinant H hForm G gForm
  simp [derivative_mul,derivative_pow,map_ofNat]
  kron_eq

section
variable [CharZero K]

private abbrev base := (Rat.castHom K).fieldRange

-- Polynomials with rational jets at 0.
private def jets : ℕ → Subring K[X]
  | 0 => base.toSubring.comap (evalRingHom 0)
  | n+1 => {
      carrier := {p | p ∈ jets n ∧ ∂p ∈ jets n}
      zero_mem' := ⟨zero_mem _,by rw [map_zero]; exact zero_mem _⟩
      one_mem' := ⟨one_mem _,by rw [derivative_one]; exact zero_mem _⟩
      add_mem' := fun a b => ⟨add_mem a.1 b.1,by rw [map_add]; exact add_mem a.2 b.2⟩
      neg_mem' := fun a => ⟨neg_mem a.1,by rw [map_neg]; exact neg_mem a.2⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1,by
        rw [derivative_mul]
        exact add_mem (mul_mem a.2 b.1) (mul_mem a.1 b.2)⟩
    }

variable {p q : K[X]} {n : ℕ}

private lemma jets_zero : p ∈ jets 0 ↔ p.eval 0 ∈ base := Iff.rfl

private lemma jets_succ : p ∈ jets (n+1) ↔ p ∈ jets n ∧ ∂p ∈ jets n := Iff.rfl

private lemma clear {x y : K} (n : x ≠ 0) (h : x ∈ base) (m : y*x ∈ base) : y ∈ base :=
  (mul_div_cancel_right₀ y n) ▸ base.div_mem m h

private lemma peel (hp : p.eval 0 ≠ 0) (h : p ∈ jets n) (m : p*q ∈ jets n) : q ∈ jets n := by
  induction n generalizing q with
  | zero =>
    rw [jets_zero] at *
    rw [eval_mul,mul_comm] at m
    exact clear hp h m
  | succ n ih =>
    rw [jets_succ] at *
    have t := ih h.1 m.1
    refine ⟨t,ih h.1 ?_⟩
    rw [← add_sub_cancel_left (∂p*q) (p*∂q), ← derivative_mul]
    exact sub_mem m.2 (mul_mem h.2 t)

private lemma jet_coeff (hp : p ∈ jets n) : p.coeff n ∈ base := by
  induction n generalizing p with
  | zero => rw [coeff_zero_eq_eval_zero]; exact jets_zero.mp hp
  | succ n ih =>
    have t := ih (jets_succ.mp hp).2
    rw [coeff_derivative] at t
    exact clear (by exact_mod_cast Nat.succ_ne_zero n) (add_mem (natCast_mem ..) (one_mem _)) t

private lemma slip (hp : ∀ n, p ∈ jets n) :
    ∃ A : ℚ[X], A.map (Rat.castHom K) = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr (fun n => jet_coeff (hp n)))

private lemma navigate (a b v : K[X]) (c : K)
    (ha : ∂(∂a) = 0) (hb : ∂(∂b) = 0)
    (nc : c ≠ 0) (det : determinant a b = C c)
    (d : D a b = C c * v)
    (v0 : v.eval 0 = 1) (w0 : (∂v).eval 0 = 0)
    (h0 : (H a b).eval 0 ∈ base) (g0 : (G a b).eval 0 ∈ base) (n : ℕ) :
    v ∈ jets n ∧ ∂v ∈ jets n ∧ H a b ∈ jets n ∧ G a b ∈ jets n := by
  have pv := polar a b ha hb
  have ph := helm a b
  have pg := tiller a b
  simp only [det,d,derivative_C_mul] at pv ph pg
  induction n with
  | zero =>
    simp only [jets_zero,v0,w0]
    exact ⟨one_mem _,zero_mem _,h0,g0⟩
  | succ n ih =>
    obtain ⟨u,w,h,g⟩ := ih
    have e : (12*v).eval 0 ≠ 0 := by simp [v0]
    have k : 12*v ∈ jets n := mul_mem (ofNat_mem ..) u
    have ne : C c ≠ 0 := C_ne_zero.mpr nc
    simp only [jets_succ]
    refine ⟨⟨u,w⟩,⟨w,peel e k ?_⟩,⟨h,peel e k ?_⟩,⟨g,peel e k ?_⟩⟩
    · rw [show 12*v*∂(∂v) = 11 * ((∂v)^2 - H a b) by kron_ideal [pv,ne]]
      exact mul_mem (ofNat_mem ..) (sub_mem (pow_mem w _) h)
    · rw [show 12*v*∂(H a b) = 20 * (∂v*H a b + G a b) by kron_ideal [ph,ne]]
      exact mul_mem (ofNat_mem ..) (add_mem (mul_mem w h) g)
    · rw [show 12*v*∂(G a b) = 30 * (∂v*G a b + (H a b)^2) by kron_ideal [pg,ne]]
      exact mul_mem (ofNat_mem ..) (add_mem (mul_mem w g) (pow_mem h _))

private lemma line (x y : K) :
    ∃ a b : K[X], a.eval 0 = x ∧ b.eval 0 = y ∧ ∂(∂a) = 0 ∧ ∂(∂b) = 0 ∧
      determinant a b = C (D x y) ∧ (∂(D a b)).eval 0 = 0 := by
  let r := (-11*x*y^10+66*x^6*y^5+x^11)/12
  let s := (y^11-66*x^5*y^6-11*x^10*y)/12
  refine ⟨C x + X*C r, C y + X*C s,by simp,by simp,by simp,by simp,?_,?_⟩
  · have e : D x y = x*s-y*r := by unfold D s r; field_simp; kron_eq
    simp [determinant,e]; ring
  · unfold D
    simp [derivative_mul,derivative_pow]
    dsimp [r,s]
    field_simp
    kron_eq

private lemma descend (h : ∀ n, p ∈ jets n)
    (r t : ℚ) (nr : r ≠ 0) (e : p.eval 0 = r*(t:K)) :
    ∃ P : ℚ[X], P.eval 0 = t ∧ p = C (r:K)*P.map (Rat.castHom K) := by
  obtain ⟨Q,rfl⟩ := slip h
  refine ⟨C (r⁻¹)*Q,?_,?_⟩
  · rw [eval_mul,eval_C]
    have g : Q.eval 0 = r*t := (Rat.castHom K).injective (by
      rw [← eval_map_apply,map_zero,map_mul]; exact e)
    rw [g,inv_mul_cancel_left₀ nr]
  · rw [Polynomial.map_mul,map_C,← mul_assoc,← C_mul]
    simp [nr]

open Reef

private lemma chart (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (E : WeierstrassCurve ℚ) [E.IsShortNF] [E.IsElliptic] :
    ∃ A B : ℚ[X], A.eval 0 = E.a₄ ∧ B.eval 0 = E.a₆ ∧
      Nonempty (Track (A.map (Rat.castHom K)) (B.map (Rat.castHom K))) := by
  obtain ⟨x,y,t⟩ := pose (spread E K)
  obtain ⟨a,b,u,w,ha,hb,det,stationary⟩ := line x y
  let c := D x y
  have d : (D a b).eval 0 = D x y :=
    (map_D (evalRingHom 0) a b).trans (congr (congrArg D u) w)
  let v := C (c⁻¹)*D a b
  have vd : D a b = C c * v := by
    unfold v; rw [← mul_assoc,← C_mul,mul_inv_cancel₀ t.d,C_1,one_mul]
  have v0 : v.eval 0 = 1 := by unfold v; rw [eval_mul,eval_C,d,inv_mul_cancel₀ t.d]
  have v1 : (∂v).eval 0 = 0 := by
    unfold v; rw [derivative_C_mul,eval_mul,stationary,mul_zero]
  have h : (H a b).eval 0 = -48*E.a₄ :=
    (map_H (evalRingHom 0) a b).trans ((congr (congrArg H u) w).trans t.h)
  have g : (G a b).eval 0 = 864*E.a₆ :=
    (map_G (evalRingHom 0) a b).trans ((congr (congrArg G u) w).trans t.g)
  have m := navigate a b v c ha hb t.d det vd v0 v1
    (by rw [h]; exact mul_mem (neg_mem (ofNat_mem ..)) ⟨_,rfl⟩)
    (by rw [g]; exact mul_mem (ofNat_mem ..) ⟨_,rfl⟩)
  obtain ⟨A,hA,eA⟩ := descend (fun n => (m n).2.2.1) (-48) E.a₄ (by norm_num) (by simpa using h)
  obtain ⟨B,hB,eB⟩ := descend (fun n => (m n).2.2.2) 864 E.a₆ (by norm_num) (by simpa)
  refine ⟨A,B,hA,hB,⟨a,b,ha,hb,?_,?_,?_⟩⟩
  · rw [det]; exact (isUnit_iff_ne_zero.mpr t.d).map C
  · simpa [map_ofNat] using eA
  · simpa [map_ofNat] using eB

end
def Meridian (A B : ℚ[X]) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
    Nonempty (Track (A.map (Rat.castHom K)) (B.map (Rat.castHom K)))

theorem compass (E : WeierstrassCurve ℚ) [E.IsShortNF] [E.IsElliptic] :
    ∃ A B : ℚ[X], A.eval 0 = E.a₄ ∧ B.eval 0 = E.a₆ ∧ Meridian A B := by
  obtain ⟨A,B,a,b,⟨t⟩⟩ := chart (AlgebraicClosure ℚ) E
  refine ⟨A,B,a,b,?_⟩
  intro K _ _ _
  let := (Rat.castHom K).toAlgebra
  let f := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] K).toRingHom
  rw [show Rat.castHom K = f.comp (Rat.castHom _) from Subsingleton.elim ..,
    ← map_map,← map_map]
  exact ⟨t.map f⟩
