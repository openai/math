module

public import OAI.NumberTheory.RankCircuits.XL.EC.Soundings
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.NormNum.IsSquare

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Low
open Reef WeierstrassCurve

variable {d : ℕ} {K : Type} [Field K]

def sea (K : Type) [Field K] (d : ℕ) : WeierstrassCurve K :=
  ⟨0,41*d,0,400*(d : K)^2,0⟩

@[local simp] lemma sea_a₁ : (sea K d).a₁ = 0 := rfl
@[local simp] lemma sea_a₂ : (sea K d).a₂ = 41*d := rfl
@[local simp] lemma sea_a₃ : (sea K d).a₃ = 0 := rfl
@[local simp] lemma sea_a₄ : (sea K d).a₄ = 400*(d : K)^2 := rfl
@[local simp] lemma sea_a₆ : (sea K d).a₆ = 0 := rfl

abbrev Sail (K : Type) [Field K] (d : ℕ) := Pt (sea K d)

lemma rod (P : Sail K d) :
    P.y^2 = P.x*(P.x+16*d)*(P.x+25*d) := by
  by_cases h : P = 0
  · simp [h]
  have e := Pt.eqn h
  simp at e
  linear_combination e

lemma y_neg (P : Sail K d) : (-P).y = -P.y := by
  by_cases h : P = 0
  · simp [h]
  rw [Pt.y_neg h]
  simp

variable [CharZero K] {P T : Sail K d}

lemma Near.ell (nd : Near d) : (sea K d).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  unfold Δ b₂ b₄ b₆ b₈ sea
  rcases nd with rfl|rfl <;> norm_num

lemma sail (nd : Near d) (x y : K) (h : y^2 = x*(x+16*d)*(x+25*d)) :
    ∃ P : Sail K d, P ≠ 0 ∧ P.x = x ∧ P.y = y := by
  let := nd.ell (K := K)
  exact ⟨Pt.mk _ x y (by simp; rw [h]; ring),Pt.mk_ne _ _ _ _,rfl,rfl⟩

lemma double : 2 • P = 0 ↔ P.y = 0 := by
  by_cases h : P = 0
  · simp [h]
  rw [two_smul,← Pt.dy_eq_zero_iff h]
  simp [Pt.dy]

omit [CharZero K] in
lemma paddle (ne : P.y ≠ 0) : P ≠ 0 ∧ P.x ≠ 0 ∧ P.x+16*d ≠ 0 ∧ P.x+25*d ≠ 0 := by
  refine ⟨fun h => ne (by simp [h]),?_⟩
  have m := pow_ne_zero 2 ne
  rw [rod,mul_ne_zero_iff,mul_ne_zero_iff,and_assoc] at m
  exact m

lemma twin (h : 2 • P ≠ 0) :
    4*(2 • P).x*(P.x*(P.x+16*d)*(P.x+25*d)) = (P.x^2-400*(d : K)^2)^2 := by
  have n := (paddle (double.not.mp h)).1
  rw [two_smul] at h ⊢
  obtain ⟨m,c⟩ := Pt.exists_chord n n h
  rw [c.x_add]
  have t := c.tangent_eq
  simp [Pt.dx,Pt.dy] at t ⊢
  kron_ideal [t,rod P]

omit [CharZero K] in
lemma line_sq (p : P ≠ 0) (t : T ≠ 0) (pt : P+T ≠ 0)
    (s : K) (root : s*(16*d-s)*(25*d-s) = 0) :
    IsSquare ((P.x+s)*(T.x+s)*((P+T).x+s)) := by
  obtain ⟨m,c⟩ := Pt.exists_chord p t pt
  use P.y-m*(P.x+s)
  rw [c.x_add]
  have a := c.cross
  simp at a ⊢
  kron_ideal [a,c.through,rod P,root]

omit [CharZero K] in
lemma line_zero (p : P ≠ 0) (t : T ≠ 0) (pt : P+T ≠ 0) :
    IsSquare (P.x*T.x*(P+T).x) := by
  simpa using line_sq p t pt 0 (by simp)

lemma double_sq (h : 2 • P ≠ 0) :
    IsSquare (2 • P).x ∧ IsSquare ((2 • P).x+16*d) := by
  obtain ⟨p,n,s,_⟩ := paddle (double.not.mp h)
  rw [two_smul] at h ⊢
  exact ⟨cancel ⟨P.x,rfl⟩ (mul_ne_zero n n) (line_zero p p h),
    cancel ⟨P.x+16*d,rfl⟩ (mul_ne_zero s s) (line_sq p p h _ (by simp))⟩

lemma halve (nd : Near d) (n : P ≠ 0) (a : IsSquare P.x)
    (b : IsSquare (P.x+16*d)) (c : IsSquare (P.x+25*d)) :
    ∃ Q, 2 • Q = P := by
  obtain ⟨r,er⟩ := a
  obtain ⟨s,es⟩ := b
  obtain ⟨t,et⟩ := c
  have dn : (d : K) ≠ 0 := by exact_mod_cast nd.pos.ne'
  have rs : r+s ≠ 0 := by kron_ideal [er,es,dn]
  have rt : r+t ≠ 0 := by kron_ideal [er,et,dn]
  have st : s+t ≠ 0 := by kron_ideal [es,et,dn]
  obtain ⟨Q,_,x,y⟩ := sail nd ((r+s)*(r+t)) ((r+s)*(r+t)*(s+t))
    (by kron_ideal [er,es,et])
  have q : Q.y ≠ 0 := by rw [y]; exact mul_ne_zero (mul_ne_zero rs rt) st
  have e : Q.x^2-400*(d : K)^2 = 2*r*Q.y := by
    rw [x,y]
    kron_ideal [er,es,et]
  have nq := double.not.mpr q
  have u := twin nq
  rw [← rod,e] at u
  rcases (Pt.x_eq_iff nq n).mp (by kron_ideal [u,er,q]) with h|h
  · exact ⟨Q,h⟩
  · exact ⟨-Q,by rw [smul_neg,h,neg_neg]⟩

lemma wake (h : 4 • P ≠ 0) : P.y ≠ 0 := by
  rw [show 4 = (2 : ℕ)*2 from rfl,mul_smul] at h
  intro y; exact h (by rw [double.mpr y,smul_zero])

omit [CharZero K] in
lemma shift (P : Sail K d) (t : 4 • T = 0) : 4 • (P+T) = 4 • P := by
  rw [smul_add,t,add_zero]

lemma anchor (t : T.y = 0) : 4 • T = 0 := by
  rw [show 4 = (2 : ℕ)*2 from rfl,mul_smul,double.mpr t,smul_zero]

lemma twenty : ∃ T : Sail ℚ 1, T ≠ 0 ∧ T.x = 20 ∧ 4 • T = 0 := by
  obtain ⟨T,n,x,y⟩ := sail (d := 1) (.inl rfl) (20 : ℚ) 180 (by norm_num)
  refine ⟨T,n,x,?_⟩
  have t := twin (P := T) (double.not.mpr (by rw [y]; norm_num))
  rw [show 4 = (2 : ℕ)*2 from rfl,mul_smul,double]
  kron_ideal [t,x,rod (2 • T),show ((1 : ℕ) : ℚ) = 1 by norm_num]

variable {R : Sail ℚ d}

lemma wave (R : Sail ℚ d) : Wave d R.x := by
  unfold Wave
  rw [← rod]; apply self_sq

lemma step0 (nd : Near d) (h : 4 • R ≠ 0) :
    ∃ A, 4 • A = 4 • R ∧ 0 < A.x := by
  obtain ⟨n,x,_⟩ := paddle (wake h)
  rcases x.lt_or_gt with neg|pos
  · obtain ⟨T,t,e,y⟩ := sail nd (-(16*(d : ℚ))) 0 (by ring)
    have u := shift R (anchor y)
    obtain ⟨z,v,_⟩ := paddle (wake (u.symm ▸ h))
    have s := (line_zero n t z).nonneg
    have dn := nd.pos
    have p := mul_pos_of_neg_of_neg neg (show T.x < 0 by rw [e]; exact neg_lt_zero.mpr (by positivity))
    exact ⟨R+T,u,((mul_nonneg_iff_of_pos_left p).mp s).lt_of_ne' v⟩
  · exact ⟨R,rfl,pos⟩

lemma step1 (nd : Near d) (h : 4 • R ≠ 0) :
    ∃ A, 4 • A = 4 • R ∧ IsSquare A.x := by
  obtain ⟨A,e,pos⟩ := step0 nd h
  obtain ⟨a,x,_⟩ := paddle (wake (e.symm ▸ h))
  rcases first nd pos (wave A) with s|⟨rfl,s⟩
  · exact ⟨A,e,s⟩
  obtain ⟨T,t,f,b⟩ := twenty
  have u := (shift A b).trans e
  obtain ⟨z,_⟩ := paddle (wake (u.symm ▸ h))
  have sq := line_zero a t z
  rw [f] at sq
  exact ⟨A+T,u,cancel s (by positivity) sq⟩

lemma step2 (nd : Near d) (h : 4 • R ≠ 0) :
    ∃ A, 4 • A = 4 • R ∧ IsSquare (A.x+16*d) ∧ IsSquare (A.x+25*d) := by
  obtain ⟨A,e,s⟩ := step1 nd h
  obtain ⟨a,x,_⟩ := paddle (wake (e.symm ▸ h))
  have pos := s.nonneg.lt_of_ne' x
  rcases second nd pos (wave A) s with ok|⟨b,c⟩
  · exact ⟨A,e,ok⟩
  obtain ⟨T,t,f,y⟩ := sail nd (0:ℚ) 0 (by simp)
  have u := (shift A (anchor y)).trans e
  obtain ⟨z,_⟩ := paddle (wake (u.symm ▸ h))
  have p := nd.pos
  refine ⟨A+T,u,cancel b (by positivity) ?_,cancel c (by positivity) ?_⟩
  · simpa only [f,zero_add] using line_sq a t z (16*d) (by simp)
  · simpa only [f,zero_add] using line_sq a t z (25*d) (by simp)

lemma row (nd : Near d) (h : 4 • R ≠ 0) :
    ∃ S, 2 • (4 • S) = 4 • R := by
  obtain ⟨A,e,b,c⟩ := step2 nd h
  obtain ⟨a,_,x,z⟩ := paddle (wake (e.symm ▸ h))
  have s : IsSquare A.x := by
    apply cancel (b.mul c) (mul_ne_zero x z)
    rw [mul_comm,← mul_assoc]
    exact wave A
  obtain ⟨S,f⟩ := halve nd a s b c
  exact ⟨S,by rw [smul_comm,f,e]⟩

lemma climb (nd : Near d) (h : 4 • R ≠ 0) (k : ℕ) :
    2^k ∣ (4 • R).x.den := by
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
    obtain ⟨S,e⟩ := row nd h
    rw [← e] at h ⊢
    obtain ⟨n,x,_⟩ := paddle (double.not.mp h)
    have s : IsSquare (4 • S).x ∧ IsSquare ((4 • S).x+16*d) := by
      rw [show 4 = (2 : ℕ)*2 from rfl,mul_smul] at n ⊢
      exact double_sq n
    exact denom nd (s.1.nonneg.lt_of_ne' x) (wave _) s.1 s.2 (twin h) (ih n)

lemma torsion (nd : Near d) (R : Sail ℚ d) : 4 • R = 0 := by
  by_contra h
  exact Nat.lt_two_pow_self.not_ge (Nat.le_of_dvd (Rat.den_pos _) (climb nd h _))

lemma twenty_only (nd : Near d) (ne : R.y ≠ 0) :
    R.x = 20*d ∨ R.x = -(20*d) := by
  have dn := nd.pos
  have h := double.not.mpr ne
  have n := (double_sq h).1.nonneg
  have b : (2 • R).x+16*d ≠ 0 := by positivity
  have c : (2 • R).x+25*d ≠ 0 := by positivity
  have t := torsion nd R
  rw [show 4 = (2 : ℕ)*2 from rfl,mul_smul,double] at t
  have x : (2 • R).x = 0 := by kron_ideal [t,b,c,rod (2 • R)]
  kron_ideal [x,twin h]

lemma bank_rat (R : Sail ℚ 1) : Bank R.x := by
  unfold Bank
  by_cases h : R.y = 0
  · kron_ideal [h,rod R,show ((1 : ℕ) : ℚ) = 1 by norm_num]
  rcases twenty_only (.inl rfl) h with e|e <;> rw [e] <;> norm_num

lemma flat_rat (R : Sail ℚ 5) : R.y = 0 := by
  by_contra h
  have w := wave R
  unfold Wave at w
  rcases twenty_only (.inr rfl) h with e|e <;> rw [e] at w <;> norm_num at w

variable (G : Gold K) {Q : Sail K 1}

lemma fixed_bank (fx : G.turn Q.x = Q.x) (fy : G.turn Q.y = Q.y) : Bank Q.x := by
  obtain ⟨x,ex⟩ := G.descend fx
  obtain ⟨y,ey⟩ := G.descend fy
  have r := rod Q
  rw [← ex,← ey] at r
  obtain ⟨S,_,s,_⟩ := sail (.inl rfl) x y (by
    apply Rat.cast_injective (α := K)
    simpa only [Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_ofNat, Nat.cast_one, mul_one] using r)
  have b := bank_rat S
  rw [s] at b
  rw [← ex]
  unfold Bank at *
  exact_mod_cast b

lemma flipped_flat (fx : G.turn Q.x = Q.x) (fy : G.turn Q.y = -Q.y) : Q.y = 0 := by
  obtain ⟨x,ex⟩ := G.descend (x := 5*Q.x) (by rw [map_mul,map_ofNat,fx])
  obtain ⟨y,ey⟩ := G.descend (x := 5*(G.d*Q.y)) (by
    rw [map_mul,map_ofNat,map_mul,G.flip,fy,neg_mul_neg])
  have r : (y : K)^2 = x*((x : K)+16*5)*((x : K)+25*5) := by
    rw [ey,ex,mul_pow,mul_pow,G.root,rod,Nat.cast_one]
    ring
  obtain ⟨S,_,_,s⟩ := sail (.inr rfl) x y (by
    apply Rat.cast_injective (α := K)
    simpa only [Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_ofNat, Nat.cast_ofNat] using r)
  rw [← s,flat_rat,Rat.cast_zero] at ey
  kron_ideal [ey,G.root]

include G in
lemma double_bank : Bank (2 • Q).x := by
  let f : Sail K 1 →+ Sail K 1 := Pt.map G.turn (by ext <;> simp [map_ofNat])
  have ff : f (f Q) = Q := by apply Pt.ext <;> simp [f,G.twice]
  have anti : f (Q-f Q) = -(Q-f Q) := by rw [map_sub,ff,neg_sub]
  have x := congrArg Pt.x anti
  have y := congrArg Pt.y anti
  rw [show f = _ from rfl,Pt.x_map,Pt.x_neg] at x
  rw [show f = _ from rfl,Pt.y_map,y_neg] at y
  have b : 2 • (Q-f Q) = 0 := double.mpr (flipped_flat G x y)
  rw [smul_sub,← map_nsmul,sub_eq_zero] at b
  refine fixed_bank G ?_ ?_
  · simpa only [f,Pt.x_map] using congrArg Pt.x b.symm
  · simpa only [f,Pt.y_map] using congrArg Pt.y b.symm

include G

lemma light_side {x : K} (b : Bank x) (s : IsSquare x) : x = 0 ∨ x = 20 := by
  obtain ⟨z,e⟩ := s
  have no (q : ℚ) (n : q < 0) (h : x = q) : False :=
    n.not_ge (G.nonneg (x := z) (by rw [sq,← e,h]))
  rcases b with k|k|k|k
  · exact (no (-25) (by norm_num) (by simpa)).elim
  · exact (no (-20) (by norm_num) (by simpa)).elim
  · exact (no (-16) (by norm_num) (by simpa)).elim
  · exact k

lemma join (Q : Sail K 1) : Bank Q.x ∨ Isle Q.x := by
  by_cases y : Q.y = 0
  · left
    unfold Bank
    have r := rod Q
    rw [Nat.cast_one,y] at r
    kron_ideal [r]
  have h := double.not.mpr y
  have t := twin h
  rw [Nat.cast_one] at t
  rcases light_side G (double_bank G) (double_sq h).1 with e|e
  · left
    unfold Bank
    kron_ideal [e,t]
  right
  have m :
      (Q.x = -10+6*G.d ∨ Q.x = 50+30*G.d) ∨
      (Q.x = -10+6*(-G.d) ∨ Q.x = 50+30*(-G.d)) := by
    kron_ideal [e,t,G.root]
  rcases m with m|m
  · exact ⟨_,G.root,m⟩
  · exact ⟨-G.d,by rw [neg_sq,G.root],m⟩

end Low

theorem lowTide : LowTide where
  pool G x y e := by
    obtain ⟨Q,_,rfl,_⟩ := Low.sail (.inl rfl) x y (by simpa)
    exact Low.join G Q
