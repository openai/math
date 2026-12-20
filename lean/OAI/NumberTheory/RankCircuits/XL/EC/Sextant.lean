module

public import OAI.NumberTheory.RankCircuits.XL.EC.Astrolabe
public import OAI.NumberTheory.RankCircuits.XL.EC.Beacon
public import OAI.NumberTheory.RankCircuits.XL.Reef.Geometry
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

variable {F K : Type} [Field F] [Field K] [CharZero F] [CharZero K]
  {E : WeierstrassCurve F} [E.IsShortNF] [E.IsElliptic]

omit [CharZero F] [E.IsShortNF] in
lemma Full.fill [Geometry] [IsAlgClosed K] (h : Full E)
    (i : F →+* K) {n : ℕ} (ne : n ≠ 0) (Q : Pt (E.map i)) (t : n • Q = 0) :
    ∃ P : Pt E, Pt.map i rfl P = Q := by
  obtain ⟨g,hg⟩ := h n ne
  have card : Nat.card (ZMod n × ZMod n) = n^2 := by
    simp [Nat.card_prod,Nat.card_zmod,sq]
  have tor (z : ZMod n × ZMod n) : n • z = 0 := by ext <;> simp [nsmul_eq_mul]
  obtain ⟨z,ez⟩ := (Geometry.fibrous (E.map i)).fill ne
    (fun z => Pt.map i rfl (g z)) card ((Pt.map_injective i rfl).comp hg)
    (fun z => by rw [← map_nsmul,← map_nsmul,tor,map_zero,map_zero]) t
  exact ⟨g z,ez⟩

namespace Star

omit [CharZero F] [CharZero K] in
lemma triple (i : F →+* K) (A B C : K) (z : F) (r : IsPrimitiveRoot z 5)
    (h : ∀ u : F, u^5 = 1 → ∃ y, i y = A + B*i u + C*(i u)^2) :
    ∃ x y, i x = A ∧ i y = B := by
  have rz := r.pow_eq_one
  obtain ⟨v,e⟩ := h 1 (by simp)
  rw [map_one,one_pow,mul_one,mul_one] at e
  have step (u : F) (n : u ≠ 1) (t : u^5 = 1) :
      ∃ x, i x = B+C*(1+i u) := by
    obtain ⟨y,f⟩ := h u t
    refine ⟨(y-v)/(u-1),?_⟩
    rw [map_div₀,map_sub,e,f,div_eq_iff ((map_ne_zero i).mpr (sub_ne_zero.mpr n)),map_sub,map_one]
    ring
  have n := r.ne_one (by decide)
  have m : z^2 ≠ 1 := fun k => (by decide : ¬ 5 ∣ (2 : ℕ)) (r.dvd_of_pow_eq_one _ k)
  have d : z-z^2 ≠ 0 := by kron_ideal [n,rz]
  obtain ⟨x,f⟩ := step z n rz
  obtain ⟨y,g⟩ := step (z^2) m (by rw [pow_right_comm,rz,one_pow])
  let c := (x-y)/(z-z^2)
  have ec : i c = C := by
    rw [show c = _ from rfl,map_div₀,div_eq_iff ((map_ne_zero i).mpr d),
      map_sub,f,g,map_sub]
    ring
  exact ⟨v-x+c*z,x-c*(1+z),by simp [e,f,ec]; ring,by simp [f,ec]⟩

lemma bearing [Geometry] [IsAlgClosed K] (h : Full E) (l : Lights F)
    (i : F →+* K) {a b : K} (p : Pose (E.map i) a b) :
    ∃ r, i r = a/b := by
  obtain ⟨z,r⟩ := l 5 (by decide)
  have echo (u : F) (t : u^5 = 1) :
      ∃ w, i w = b^2/D a b + (-a*b/D a b)*i u + (-(a^2)/D a b)*(i u)^2 := by
    have k : (i u)^5 = 1 := by rw [← map_pow,t,map_one]
    obtain ⟨Q,_,tQ,e⟩ := p.rotor k
    obtain ⟨P,rfl⟩ := h.fill i (by decide) Q tQ
    have d : i (dex P) = dex (Pt.map i rfl P) := by
      simp [dex,← map_nsmul]
    refine ⟨u/dex P,?_⟩
    rw [map_div₀,d]
    have nz : i u ≠ 0 := by kron_ideal [k]
    have nd := left_ne_zero_of_mul (e.trans_ne (mul_ne_zero p.d nz))
    field_simp [nd,p.d]
    kron_ideal [e]
  obtain ⟨x,y,e,f⟩ := triple i _ _ _ z r echo
  refine ⟨-y/x,?_⟩
  rw [map_div₀,map_neg,e,f]
  field_simp [p.d,p.b_ne]

lemma coordinate [Geometry] (h : Full E) (l : Lights F) :
    ∃ r : F, D r 1 ≠ 0 ∧ E.j * (D r 1)^5 = (H r 1)^3 := by
  let i := algebraMap F (AlgebraicClosure F)
  obtain ⟨a,b,p⟩ := pose (E.map i)
  obtain ⟨r,t⟩ := bearing h l i p
  have e : b*(i r) = a := by rw [t,mul_div_cancel₀ _ p.b_ne]
  have d : D a b = b^12 * i (D r 1) := by rw [map_D,map_one,← D_scale,e,mul_one]
  have g : H a b = b^20 * i (H r 1) := by rw [map_H,map_one,← H_scale,e,mul_one]
  refine ⟨r,fun s => p.d (by rw [d,s,map_zero,mul_zero]),i.injective ?_⟩
  have j := p.j
  rw [d,g,mul_pow,mul_pow,← pow_mul,← pow_mul,(E.map_j i)] at j
  rw [map_mul,map_pow,map_pow]
  exact mul_left_cancel₀ (pow_ne_zero 60 p.b_ne) ((mul_left_comm ..).trans j)

lemma quintic [Geometry] (h : Full E) (l : Lights F) :
    ∃ z : F, E.j = z^3*(z^2+5*z+40) := by
  obtain ⟨r,d,j⟩ := coordinate h l
  refine ⟨(r^12+r^11-6*r^10-20*r^9+15*r^8-24*r^7+11*r^6+
    24*r^5+15*r^4+20*r^3-6*r^2-r+1)/D r 1,?_⟩
  rw [(eq_div_iff (pow_ne_zero _ d)).mpr j]
  field_simp [d]
  unfold H hForm D
  kron_eq
