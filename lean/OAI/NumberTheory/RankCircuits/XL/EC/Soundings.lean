module

public import OAI.NumberTheory.RankCircuits.XL.EC.Pool
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Squarefree

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Low

variable {d : ℕ} {x : ℚ}

def Near (d : ℕ) : Prop := d = 1 ∨ d = 5

lemma Near.pos (h : Near d) : 0 < d := by rcases h with rfl|rfl <;> decide

def Wave (d : ℕ) (x : ℚ) : Prop :=
  IsSquare (x*(x+16*d)*(x+25*d))

lemma self_sq {R : Type*} [Monoid R] (a : R) : IsSquare (a ^ 2) :=
  ⟨a,sq _⟩

lemma cancel {R : Type*} [Field R] {a b : R} (ha : IsSquare a)
    (ne : a ≠ 0) (h : IsSquare (a*b)) : IsSquare b := by
  simpa only [mul_div_cancel_left₀ _ ne] using h.div ha

private lemma cut {a b : ℕ} (ha : IsSquare a) (ne : a ≠ 0)
    (h : IsSquare (a*b)) : IsSquare b := by
  rw [← Rat.isSquare_natCast_iff] at *
  rw [Nat.cast_mul] at h
  exact cancel ha (by exact_mod_cast ne) h

private lemma pair {a b : ℕ} (pa : 0 < a) (h : IsSquare (a*b)) :
    ∃ c u w : ℕ, Squarefree c ∧ a = c*u^2 ∧ b = c*w^2 := by
  obtain ⟨u,c,rfl,hc⟩ := exists_sq_mul_squarefree a
  rw [mul_assoc] at h
  obtain ⟨z,hz⟩ := cut (self_sq u) (left_ne_zero_of_mul pa.ne') h
  obtain ⟨w,rfl⟩ := hc.isRadical 2 z (by rw [sq,← hz]; exact dvd_mul_right ..)
  exact ⟨c,u,w,hc,mul_comm ..,mul_left_cancel₀ hc.ne_zero (by rw [hz]; ring)⟩

structure Foam (d : ℕ) (x : ℚ) (a v : ℕ) : Prop where
  den : x.den = v^2
  val : x * v^2 = a
  pos : 0 < a
  co : a.Coprime (v^2)
  wave : IsSquare (a*((a+16*d*v^2)*(a+25*d*v^2)))

lemma foam (pos : 0 < x) (h : Wave d x) : ∃ a v, Foam d x a v := by
  have pn := x.den_pos
  have pi := Rat.num_pos.mpr pos
  have pa : 0 < x.num.natAbs := by omega
  have val : x * x.den = x.num.natAbs := by
    rw [← (div_eq_iff (by positivity)).mp (Rat.num_div_den x)]
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg pi.le]
  have co := x.reduced
  generalize ed : x.den = n at pn val co
  generalize x.num.natAbs = a at pa val co
  have sq : IsSquare (n * (a*((a+16*d*n)*(a+25*d*n)))) := by
    rw [← Rat.isSquare_natCast_iff]
    push_cast
    refine (congrArg IsSquare ?_).mpr (IsSquare.mul h (self_sq ((n : ℚ)^2)))
    rw [← val]; kron_eq
  obtain ⟨c,v,w,_,rfl,e⟩ := pair pn sq
  have H := co.symm
  have := Nat.eq_one_of_dvd_coprimes
    (H.mul_right (Nat.Coprime.mul_right
      ((Nat.coprime_add_mul_right_right _ _ (16*d)).mpr H)
      ((Nat.coprime_add_mul_right_right _ _ (25*d)).mpr H)))
    (dvd_mul_right c _) (by rw [e]; exact dvd_mul_right ..)
  subst c
  simp only [one_mul] at *
  push_cast at val
  refine ⟨a,v,ed,val,pa,co,?_⟩
  rw [e]
  exact self_sq _

private def residues : List (ZMod 16) := [0,1,4,9]

private lemma res : ∀ z : ZMod 16, z^2 ∈ residues := by decide

private lemma test :
    ∀ c ∈ ([2,10] : List (ZMod 16)),
    ∀ d ∈ ([1,5] : List (ZMod 16)),
    ∀ u ∈ residues, ∀ v ∈ residues,
    c*u*u+41*d*u*v+8*v*v ∈ residues → 8*v=0 := by decide

private lemma test' :
    ∀ u v w : ZMod 3,
    5*u^2*u^2+41*5*u^2*v^2+2000*v^2*v^2 = w^2 → u=0 ∧ v=0 := by decide

private lemma quartic (nd : Near d) (c u v w : ℕ) (hc : c ∣ 10)
    (co : Nat.Coprime (c*u^2) (v^2))
    (h : ∀ j, 400*d^2 = c*j →
      c*u^2*u^2+41*d*u^2*v^2+j*v^2*v^2 = w^2) :
    c = 1 ∨ c = 5 ∧ d = 1 := by
  have ns : c = 1 ∨ c = 5 ∨ (c = 2 ∨ c = 10) := by
    have ct := Nat.le_of_dvd (by decide) hc
    interval_cases c <;> first | decide | contradiction
  rcases ns with e|rfl|even
  · exact .inl e
  · rcases nd with rfl|rfl
    · exact .inr ⟨rfl,rfl⟩
    have r := congrArg (Nat.cast (R := ZMod 3)) (h 2000 (by decide))
    push_cast at r
    obtain ⟨eu,ev⟩ := test' _ _ _ r
    rw [ZMod.natCast_eq_zero_iff] at eu ev
    exact False.elim ((by decide : 3 ≠ (1 : ℕ)) (Nat.eq_one_of_dvd_coprimes co
      (by rw [sq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left eu _) _)
      (by rw [sq]; exact dvd_mul_of_dvd_left ev _)))
  let j := 400*d^2/c
  have r := congrArg (Nat.cast (R := ZMod 16))
    (h j (by rcases even with rfl|rfl <;> rcases nd with rfl|rfl <;> rfl))
  have ej : (j : ZMod 16) = 8 := by
    unfold j; rcases even with rfl|rfl <;> rcases nd with rfl|rfl <;> decide
  push_cast at r
  rw [ej] at r
  have dv : 16 ∣ 8*v^2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    apply test c (by rcases even with rfl|rfl <;> decide) d
      (by rcases nd with rfl|rfl <;> decide) ((u : ZMod 16)^2) (res _) _ (res _)
    rw [r]
    apply res
  exact False.elim ((by decide : 2 ≠ (1 : ℕ)) (Nat.eq_one_of_dvd_coprimes co
    (dvd_mul_of_dvd_left (by omega) _) (by omega)))

lemma Foam.ne {a v} (f : Foam d x a v) : (v : ℚ)^2 ≠ 0 := by
  rw [← Nat.cast_pow,← f.den]
  positivity

lemma first (nd : Near d) (pos : 0 < x) (h : Wave d x) :
    IsSquare x ∨ (d = 1 ∧ IsSquare (x*20)) := by
  obtain ⟨a,v,f⟩ := foam pos h
  obtain ⟨c,u,w,hc,rfl,g⟩ := pair f.pos f.wave
  have e : c*(c*u^2*u^2+41*d*u^2*v^2) + 400*d^2*(v^2)^2 = c*w^2 := by
    rw [← g]
    ring
  have m : c ∣ 400*d^2*(v^2)^2 :=
    (Nat.dvd_add_right (dvd_mul_right c _)).mp (e.symm ▸ dvd_mul_right ..)
  have m' := ((f.co.of_dvd_left (dvd_mul_right c _)).pow_right 2).dvd_of_dvd_mul_right m
  have t : c ∣ 10 := hc.isRadical 4 _ (m'.trans (by rcases nd with rfl|rfl <;> decide))
  have k := quartic nd c u v w t f.co (fun j hj => mul_left_cancel₀ hc.ne_zero (by
    rw [← e,hj]; ring))
  have v' := f.val
  rcases k with rfl | ⟨rfl,q⟩
  · left
    apply cancel (self_sq _) f.ne
    rw [mul_comm,v',one_mul,Nat.cast_pow]
    exact self_sq _
  · right
    refine ⟨q,cancel (self_sq _) f.ne ?_⟩
    rw [← mul_assoc,mul_comm _ x,v']
    push_cast
    exact ⟨10*u,by ring⟩

private def bits : List (ZMod 4) := [0,1]
private lemma bits_mem : ∀ z : ZMod 4, z^2 ∈ bits := by decide
private lemma bits_test :
    ∀ a ∈ bits, ∀ n ∈ bits, ∀ u ∈ bits, ∀ w ∈ bits,
      a+16*1*n = 3*u → a+25*1*n = 3*w → a = 0 ∧ n = 0 := by decide

private lemma triple (nd : Near d) (c a v u w : ℕ) (hc : c ∣ 3*d)
    (co : a.Coprime (v^2)) (ha : IsSquare a)
    (e : a+16*d*v^2 = c*u^2) (f : a+25*d*v^2 = c*w^2) :
    c = 1 ∨ c = d := by
  by_contra k
  have d4 : (d : ZMod 4) = 1 := by rcases nd with rfl|rfl <;> decide
  have c4 : (c : ZMod 4) = 3 := by
    have le := Nat.le_of_dvd (Nat.mul_pos (by decide) nd.pos) hc
    rcases nd with rfl|rfl <;> interval_cases c <;> first | contradiction | decide
  have aa : (a : ZMod 4) ∈ bits := by
    obtain ⟨s,rfl⟩ := ha
    rw [Nat.cast_mul,← sq]
    apply bits_mem
  have e' := congrArg (Nat.cast (R := ZMod 4)) e
  have f' := congrArg (Nat.cast (R := ZMod 4)) f
  push_cast at e' f'
  rw [c4,d4] at e' f'
  obtain ⟨x',y'⟩ := bits_test _ aa _ (bits_mem _) _ (bits_mem _) _ (bits_mem _) e' f'
  rw [← Nat.cast_pow] at y'
  rw [ZMod.natCast_eq_zero_iff] at x' y'
  exact (by decide : 4 ≠ (1 : ℕ)) (Nat.eq_one_of_dvd_coprimes co x' y')

lemma Foam.square {a v} (f : Foam d x a v) (s : IsSquare x) : IsSquare a := by
  rw [← Rat.isSquare_natCast_iff,← f.val]
  exact s.mul (self_sq _)

lemma second (nd : Near d) (pos : 0 < x) (h : Wave d x) (s : IsSquare x) :
    IsSquare (x+16*d) ∧ IsSquare (x+25*d) ∨
    IsSquare ((x+16*d)*(16*d)) ∧ IsSquare ((x+25*d)*(25*d)) := by
  obtain ⟨a,v,f⟩ := foam pos h
  have pa := f.pos
  obtain ⟨c,u,w,hc,e,g⟩ := pair (by positivity) (cut (f.square s) pa.ne' f.wave)
  have dm : c ∣ a+16*d*v^2 := e.symm ▸ dvd_mul_right ..
  have co := ((Nat.coprime_add_mul_right_right _ _ _).mpr f.co.symm).symm.of_dvd_left dm
  have k : c ∣ 9*d*v^2 := (Nat.dvd_add_right dm).mp (by
    rw [show _+_ = a+25*d*v^2 by ring,g]; exact dvd_mul_right ..)
  have r : c ∣ 3*d :=
    hc.isRadical 2 _ ((co.dvd_of_dvd_mul_right k).trans ⟨d,by ring⟩)
  have e' := congrArg (Nat.cast (R := ℚ)) e
  have g' := congrArg (Nat.cast (R := ℚ)) g
  rcases triple nd c a v u w r f.co (f.square s) e g with rfl|cd
  · push_cast at e' g'
    exact .inl ⟨cancel (self_sq _) f.ne ⟨u,by kron_ideal [f.val,e']⟩,
      cancel (self_sq _) f.ne ⟨w,by kron_ideal [f.val,g']⟩⟩
  · subst c
    push_cast at e' g'
    exact .inr ⟨cancel (self_sq _) f.ne ⟨4*d*u,by kron_ideal [f.val,e']⟩,
      cancel (self_sq _) f.ne ⟨5*d*w,by kron_ideal [f.val,g']⟩⟩

private def squares : List (ZMod 32) := [0,1,4,9,16,17,25]

private lemma sq_mem : ∀ z : ZMod 32, z^2 ∈ squares := by decide
private lemma sq_check :
    ∀ a ∈ squares, a+16 ∈ squares → 16*a = 0 → 2*a = 0 := by decide

private lemma sq_cast {n : ℕ} (s : IsSquare n) : (n : ZMod 32) ∈ squares := by
  obtain ⟨t,rfl⟩ := s
  rw [Nat.cast_mul,← sq]
  exact sq_mem _

private lemma even_aux {a n : ℕ} (sa : IsSquare a) (sb : IsSquare (a+16*n))
    (ae : 2 ∣ a) (no : Odd n) : 16 ∣ a := by
  have m := sq_cast sb
  obtain ⟨t,rfl⟩ := no
  rw [show a+16*(2*t+1) = a+16+32*t by ring] at m
  push_cast at m
  rw [show (32 : ZMod 32) = 0 by decide,zero_mul,add_zero] at m
  have h := (ZMod.natCast_eq_zero_iff (16*a) 32).mpr (by omega)
  push_cast at h
  have q : 32 ∣ 2*a := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast; exact sq_check _ (sq_cast sa) m h)
  omega

private lemma inc {n k : ℕ} (nk : 2^k ∣ n) (z : ℚ) (b o : ℤ)
    (odd : Odd o) (e : z*(4*n)*b = (o : ℚ)) : 2^(k+1) ∣ z.den := by
  have f : o*z.den = z.num*(4*n)*b := by
    exact_mod_cast (show (o : ℚ)*z.den = (z.num : ℚ)*(4*n)*b by
      rw [← e,← Rat.mul_den_eq_num]; ring)
  have g : IsCoprime (2 : ℤ) o := Int.prime_two.irreducible.coprime_iff_not_dvd.mpr
    (mt even_iff_two_dvd.mpr (Int.not_even_iff_odd.mpr odd))
  have : (2 : ℤ)^(k+1) ∣ z.den := g.pow_left.dvd_of_dvd_mul_left (by
    rw [f,pow_succ,mul_comm _ 2]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (mul_dvd_mul (by decide) (by exact_mod_cast nk)) _) _)
  exact_mod_cast this

private lemma denom_aux {k n a m : ℕ} (nk : 2^k ∣ n) (z : ℚ)
    (sa : IsSquare a) (sb : IsSquare (a+16*m)) (mo : 2 ∣ a → Odd m)
    (e : z*(4*n)*(a*(a+16*m)*(a+25*m)) = ((a : ℚ)^2-400*(m : ℚ)^2)^2) :
    2^(k+1) ∣ z.den := by
  by_cases ae : 2 ∣ a
  · have odd := mo ae
    obtain ⟨t,rfl⟩ := even_aux sa sb ae odd
    refine inc nk z (t*(t+m)*(16*t+25*m)) ((16*(t : ℤ)^2-25*(m : ℤ)^2)^2) ?_ ?_
    · exact (((by decide : Even (16 : ℤ)).mul_right _).sub_odd
        ((by decide : Odd (25 : ℤ)).mul odd.natCast.pow)).pow
    · push_cast at e ⊢
      kron_ideal [e]
  · have odd : Odd a := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp ae)
    refine inc nk z (a*(a+16*m)*(a+25*m)) (((a : ℤ)^2-400*(m : ℤ)^2)^2) ?_ ?_
    · exact (odd.natCast.pow.sub_even ((by decide : Even (400 : ℤ)).mul_right _)).pow
    · push_cast; exact e

lemma denom (nd : Near d) (pos : 0 < x) (h : Wave d x)
    (s : IsSquare x) (t : IsSquare (x+16*d))
    {z : ℚ} (e : 4*z*(x*(x+16*d)*(x+25*d)) = (x^2-400*(d : ℚ)^2)^2)
    {k : ℕ} (den : 2^k ∣ x.den) : 2^(k+1) ∣ z.den := by
  obtain ⟨a,v,f⟩ := foam pos h
  rw [f.den] at den
  refine denom_aux (m := d*v^2) den z (f.square s) ?_ ?_ ?_
  · rw [← Rat.isSquare_natCast_iff]
    push_cast
    rw [← f.val,← mul_assoc,← add_mul]
    exact t.mul (self_sq _)
  · intro ae
    refine Odd.mul (by rcases nd with rfl|rfl <;> decide)
      (Nat.not_even_iff_odd.mp (fun hv => ?_))
    exact (by decide : 2 ≠ (1 : ℕ)) (Nat.eq_one_of_dvd_coprimes f.co ae
      (even_iff_two_dvd.mp hv))
  · push_cast
    rw [← f.val]
    linear_combination (norm := kron_eq) (v : ℚ)^8 * e
