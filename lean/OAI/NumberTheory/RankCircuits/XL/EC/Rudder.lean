module

public import OAI.NumberTheory.RankCircuits.XL.EC.Glow

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

namespace Rudder

variable {F : Type} [Field F]

-- Ingredients in the j map.
def H (t : F) := t^2+5*t+13
def L (t : F) := t^4+7*t^3+20*t^2+19*t+1
def E (t : F) := t^2+6*t+13
def G (t : F) := t^6+10*t^5+46*t^4+108*t^3+122*t^2+38*t-1

lemma split (t : F) : H t * L t ^ 3 = E t * G t ^ 2 + 1728*t := by
  unfold H L E G
  kron_eq

-- The normalized cubic X³+A X²+B X+c/4.
def I (A B : F) := 16*(A^2-3*B)
def disc (A B c : F) := 16*A^2*B^2-64*B^3-16*A^3*c-27*c^2+72*A*B*c

variable [CharZero F]

private lemma invariant (A B c U V p t : F)
    (e : V = U+p)
    (quad : (p-1)*U^2 + (p^3+p-1)*U + p^4 = 0)
    (p0 : p ≠ 0) (p1 : p-1 ≠ 0)
    (t' : t = -(p^3+p^2-4*p+1)/(p*(p-1)))
    (u1 : U+1 ≠ 0) (v1 : V+1 ≠ 0)
    (c0 : c ≠ 0)
    (ec : c = (U^2*V)/((U+1)*(V+1)))
    (eb : B = (U/(U+1)-c)/2)
    (ea : A = B^2/c-1) :
    I A B ^ 3 * t = disc A B c * (H t * L t ^ 3) := by
  let W := U*(p-1)
  have r : W^2 = -(p^4*(p-1)) + (-(p^3+p-1))*W := by
    dsimp [W]; linear_combination (p-1)*quad
  have s : U = W/(p-1) := (eq_div_iff p1).mpr rfl
  unfold I disc H L
  rw [ea,eb,t']
  field_simp
  rw [ec]
  field_simp
  rw [e,s]
  field_simp
  kron_eq [r]

def Route (j : F) : Prop :=
  ∃ t : F, j*t = H t * L t ^ 3 ∧ IsSquare (E t)

omit [CharZero F] in
private lemma splitRatio (u : F) (nu : u ≠ 0) (n : u ≠ 1) :
    ∃ U : F, U ≠ 0 ∧ U+1 ≠ 0 ∧ u = U/(U+1) := by
  let U := u/(1-u)
  have k : 1-u ≠ 0 := sub_ne_zero.mpr n.symm
  have e : U+1 = (1-u)⁻¹ := by unfold U; field_simp; ring
  exact ⟨U,div_ne_zero nu k,e.trans_ne (inv_ne_zero k),by
    rw [e,div_inv_eq_mul]; exact (div_mul_cancel₀ _ k).symm⟩

private lemma course (j A B c u v w z : F)
    (j' : j*disc A B c = I A B ^ 3) (d : disc A B c ≠ 0)
    (c0 : c ≠ 0)
    (a : A = B^2/c-1) (b : u = 2*B+c)
    (nu : u ≠ 0) (m : u ≠ 1)
    (nv : v ≠ 0) (l : v ≠ 1) (k : u ≠ v)
    (r : u^2*v*1 = c*(1-u))
    (s : v^2*w*u = c*(1-v))
    (t : w^2*z*v = c*(1-w))
    (h : z^2*z*w = c*(1-z)) :
    Route j := by
  obtain ⟨U,U0,U1,eu⟩ := splitRatio u nu m
  obtain ⟨V,V0,V1,ev⟩ := splitRatio v nv l
  let p := V-U
  have e : V = U+p := by dsimp [p]; ring
  have ec : c = U^2*V/((U+1)*(V+1)) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr m.symm)
    rw [← r,eu,ev]
    field_simp; kron_eq
  have ew : w = U/V := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 nv) nu)
    rw [mul_right_comm _ _ w,s,ec,eu,ev]
    field_simp; kron_eq
  have ez : z = p*V/(U+1) := by
    have nw : w ≠ 0 := ew.trans_ne (div_ne_zero U0 V0)
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 nw) nv)
    rw [mul_right_comm _ _ z,t,ec,ew,ev]
    field_simp; dsimp [p]
  have quad : (p-1)*U^2 + (p^3+p-1)*U + p^4 = 0 := by
    have q : U*V/(U+1)^3 ≠ 0 := div_ne_zero (mul_ne_zero U0 V0) (pow_ne_zero _ U1)
    apply mul_left_cancel₀ q
    rw [mul_zero,← sub_eq_zero.mpr h,ez,ew,ec]
    field_simp; dsimp [p]; kron_eq
  have p0 : p ≠ 0 := fun hp => k (by rw [eu,ev,e,hp,add_zero])
  have p1 : p-1 ≠ 0 := by kron_ideal [quad,U1]
  let T := -(p^3+p^2-4*p+1)/(p*(p-1))
  refine ⟨T,?_,?_⟩
  · apply mul_left_cancel₀ d
    rw [← mul_assoc,mul_comm _ j,j']
    exact invariant A B c U V p T e quad p0 p1 rfl U1 V1 c0 ec
      (by rw [← eu,b]; field_simp; ring) a
  · use (2*(p-1)*U+(p^3+p-1))/(p*(p-1))
    unfold E T
    field_simp
    kron_ideal [quad]

variable {D : WeierstrassCurve F} [D.IsShortNF] {P Q : Pt D}

-- Sum and product of x-coordinates on adding and subtracting P from Q.
private lemma moments (p : P ≠ 0) (q : Q ≠ 0)
    (u : Q+P ≠ 0) (v : Q-P ≠ 0) :
    let r := Q.x-P.x
    let s := (Q+P).x-P.x
    let t := (Q-P).x-P.x
    let A := 3*P.x
    let B := 3*P.x^2+D.a₄
    let c := 4*P.y^2
    r^2*(s+t) = 2*B*r+c ∧
    r^2*s*t = B^2-c*(A+r) := by
  obtain ⟨m,h⟩ := Pt.exists_chord q p u
  rw [sub_eq_add_neg Q] at v ⊢
  obtain ⟨n,k⟩ := Pt.exists_chord q (neg_ne_zero.mpr p) v
  have a := h.through
  have b := k.through
  rw [Pt.x_neg,sneg] at b
  constructor
  · rw [h.x_add,k.x_add]
    simp
    kron_ideal [a,b,seqn p,seqn q]
  · have i := h.symm.derivative
    have j := k.symm.derivative
    rw [add_comm] at i j
    simp [Pt.dx,Pt.dy,sneg] at i j
    have h' := h.cross
    simp at h'
    kron_ideal [i,j,a,b,h']

lemma level [D.IsElliptic] (f : Full D) : Route D.j := by
  obtain ⟨g,hg⟩ := f 13 (by decide)
  let h : ZMod 13 →+ Pt D := g.comp (AddMonoidHom.inl _ _)
  have inj : Function.Injective h := fun _ _ e => congrArg Prod.fst (hg e)
  have n {i} (hi : i ≠ 0) : h i ≠ 0 := (map_eq_zero_iff _ inj).not.mpr hi
  have x (i j) (s : i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧ i ≠ -j) : (h i).x ≠ (h j).x := by
    apply (Pt.x_eq_iff (n s.1) (n s.2.1)).not.mpr
    rintro (e|e)
    · exact s.2.2.1 (inj e)
    rw [← map_neg] at e
    exact s.2.2.2 (inj e)
  let P := h 1
  let a := (h 2).x-P.x
  have an : a ≠ 0 := sub_ne_zero.mpr (x 2 1 (by decide))
  let A := 3*P.x/a
  let B := (3*P.x^2+D.a₄)/a^2
  let c := 4*P.y^2/a^3
  let X (i) := ((h i).x-P.x)/a
  have one : X 1 = 0 := by simp [X,P]
  have two : X 2 = 1 := div_self an
  have eq := seqn (show P ≠ 0 from n (by decide))
  have dd : disc A B c = D.Δ/a^6 := by
    rw [D.Δ_of_isShortNF]
    unfold disc A B c
    rw [eq]
    field_simp
    kron_eq
  have ci : I A B = D.c₄/a^2 := by
    rw [D.c₄_of_isShortNF]
    unfold I A B
    field_simp
    ring
  have dn : disc A B c ≠ 0 := dd.trans_ne (div_ne_zero (edisc D) (pow_ne_zero _ an))
  have j : D.j * disc A B c = I A B ^ 3 := by
    rw [dd,ci,div_pow,← pow_mul,← mul_div_assoc,jmul]
  have m (i k r) (s : i ≠ 0 ∧ k ≠ 0 ∧ r ≠ 0 ∧ k = i+1 ∧ r = i-1) :
      X i ^ 2 * (X k + X r) = 2*B*X i+c ∧
      X i ^ 2 * X k * X r = B^2-c*(A+X i) := by
    have ek : h i + P = h k := by rw [s.2.2.2.1,map_add]
    have er : h i - P = h r := by rw [s.2.2.2.2,map_sub]
    have t := moments (P := P) (n (by decide)) (n s.1)
      (ek.trans_ne (n s.2.1)) (er.trans_ne (n s.2.2.1))
    rw [ek,er] at t
    dsimp only at t
    dsimp only [X,B,c,A]
    constructor
    · field_simp; kron_ideal [t.1]
    · field_simp; kron_ideal [t.2]
  have ne (i k) (s : i ≠ 0 ∧ k ≠ 0 ∧ i ≠ k ∧ i ≠ -k) : X i ≠ X k := by
    unfold X
    rw [Ne, div_left_inj' an, sub_left_inj]
    exact x _ _ s
  have seven : X 7 = X 6 := by
    unfold X; rw [show 7 = -(6 : ZMod 13) by decide, map_neg,Pt.x_neg]
  have t := m 2 3 1 (by decide)
  rw [one,two] at t
  have nc : c ≠ 0 := by
    unfold disc at dn
    kron_ideal [dn,t.2]
  have step (i k r) (s : i ≠ 0 ∧ k ≠ 0 ∧ r ≠ 0 ∧ k = i+1 ∧ r = i-1) :
      X i ^ 2 * X k * X r = c*(1-X i) := by
    rw [(m i k r s).2]; kron_ideal [t.2]
  exact course _ _ _ _ (X 3) (X 4) (X 5) (X 6) j dn nc
    (by kron_field [t.2,nc]) (by kron_ideal [t.1])
    (one ▸ ne 3 1 (by decide)) (two ▸ ne 3 2 (by decide))
    (one ▸ ne 4 1 (by decide)) (two ▸ ne 4 2 (by decide))
    (ne 3 4 (by decide))
    (two ▸ step 3 4 2 (by decide))
    (step 4 5 3 (by decide)) (step 5 6 4 (by decide))
    (by simpa only [seven] using step 6 7 5 (by decide))
