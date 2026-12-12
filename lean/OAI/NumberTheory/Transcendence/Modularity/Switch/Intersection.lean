module

public import OAI.NumberTheory.Transcendence.Modularity.Switch.Descent

/-!
# Intersecting two level conditions

Two elementary reductions to our Mordell-Weil calculation.

1. If j=(t²+10t+5)³/t is rational, not 0,1728, with t in ℚ(√5),
   and there is a 3-line over ℚ(√5), then j has only 4 possibilities.
   The simultaneous level structure gives a point on X₀(15).

2. Under the same t-condition, if a pair of 3-lines is rational,
   there are only 2 possibilities for j. Here the pair condition gives
   a parameter k: j=k³ and k²+12k+144 is a square.

No need for the theory of modular curves here; just explicit equations and
maps to a genus-one model.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Switch

open Descent

variable {K : Type} [Field K]

def AtFive (j t : K) : Prop := j*t = (t^2 + 10*t + 5)^3

def Four (j : ℚ) : Prop :=
  j = -25/2 ∨ j = -121945/32 ∨ j = -349938025/8 ∨ j = 46969655/32768

def Two (j : ℚ) : Prop :=
  j = (11/2)^3 ∨ j = (-1189/32)^3

namespace Intersection

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Equation after forgetting sign in the 3-line computation. -/
def Link (x t : K) : Prop :=
  -4*(x-9)^3*t^2 - 4*(x-9)^2*(13*x-225)*t + (x-45)^3*(x-5) = 0

variable {x t : K} {j : ℚ} (k : Five K)

theorem Link.square (h : Link x t) (hx : 0 ≤ x) :
    IsSquare (x * (x-9) * (x-25)) := by
  have : x + 27 ≠ 0 := by positivity
  refine ⟨(x-9)*(2*(x-9)*t + 13*x-225)/(x+27), ?_⟩
  field_simp
  unfold Link at h
  linear_combination (x-9) * h

/-- Last two cases of the descent list are paired by conjugation. -/
theorem trace_relation (x c r : K) (hc : k.tau c = c) (hr : k.tau r = r)
    (h : (x-c)^2 = 5*r^2) : k.tau x = 2*c-x := by
  rw [← k.sq, ← mul_pow, sq_eq_sq_iff_eq_or_eq_neg] at h
  rcases h with h|h <;> rw [sub_eq_iff_eq_add] at h <;> rw [h] <;>
    simp only [map_add, map_mul, map_neg, hc, hr, k.neg] <;> ring

theorem trace30 (h : x^2-30*x+45 = 0) : k.tau x = 30-x :=
  (trace_relation k x 15 6 (by rw [map_ofNat]) (by rw [map_ofNat]) (by linear_combination h)).trans (by ring)

theorem trace150 (h : x^2-150*x+1125 = 0) : k.tau x = 150-x :=
  (trace_relation k x 75 30 (by rw [map_ofNat]) (by rw [map_ofNat]) (by linear_combination h)).trans (by ring)

/--
In either quadratic case, there cannot be a common nonzero j-invariant
for x and its conjugate. Direct elimination.
-/
theorem no_pair (x y j t u : K)
    (hx : (x^2 - 30*x + 45 = 0 ∧ y = 30-x) ∨ (x^2 - 150*x + 1125 = 0 ∧ y = 150-x))
    (nz : j ≠ 0)
    (a : AtFive j t) (b : AtFive j u)
    (c : Link x t) (d : Link y u) : False := by
  rcases hx with ⟨h,rfl⟩|⟨h,rfl⟩ <;>
    unfold Link AtFive at * <;>
    grobner

include k in
theorem Link.four (h : Link x t) (hx : 0 ≤ x) (nz : j ≠ 0) (hj : AtFive (j:K) t) :
    Four j := by
  have bad (step : (x^2 - 30*x + 45 = 0 ∧ k.tau x = 30-x) ∨
      (x^2 - 150*x + 1125 = 0 ∧ k.tau x = 150-x)) : False :=
    no_pair x _ _ _ (k.tau t) step (Rat.cast_ne_zero.mpr nz) hj
      (by unfold AtFive at *; simpa [map_ofNat] using congrArg k.tau hj) h
      (by unfold Link at *; simpa [map_ofNat] using congrArg k.tau h)
  have list := k.list (h.square hx)
  unfold AtFive Link at *
  rcases list with rfl|rfl|rfl|rfl|rfl|e|e
  · right; left; apply Rat.cast_injective (α := K); clear bad; push_cast; grobner
  · norm_num at h
  · right; right; right; apply Rat.cast_injective (α := K); clear bad; push_cast; grobner
  · right; right; left; apply Rat.cast_injective (α := K); clear bad; push_cast; grobner
  · left; apply Rat.cast_injective (α := K); clear bad; push_cast; grobner
  · exact (bad (.inl ⟨e,trace30 k e⟩)).elim
  · exact (bad (.inr ⟨e,trace150 k e⟩)).elim

end Intersection

/-- x-coordinate equation for 3-torsion on y²=x³-3ax+2b. -/
def Line3 (a b x : K) : Prop :=
  x^4 - 6*a*x^2 + 8*b*x - 3*a^2 = 0

lemma Line3.scale {a b x : K} (h : Line3 a b x) (u : K) :
    Line3 (u^2*a) (u^3*b) (u*x) := by
  unfold Line3 at *
  linear_combination u^4 * h

namespace Intersection

variable [LinearOrder K] [IsStrictOrderedRing K]
variable {j t a b x : K}

lemma twist (ha : a ≠ 0) (hb : b ≠ 0)
    (hj : j * (a^3-b^2) = 1728*a^3)
    {A B : K} (hj' : j * (A^3-B^2) = 1728*A^3)
    (l : Line3 a b x) : ∃ z, Line3 A B z := by
  have nj : j ≠ 0 := by rintro rfl; simp [ha] at hj
  have sq : B^2 * a^3 = b^2 * A^3 := by
    apply mul_left_cancel₀ nj
    linear_combination A^3 * hj - a^3 * hj'
  by_cases nz : A = 0
  · exact ⟨0, by unfold Line3; rw [nz]; ring⟩
  let u := B*a/(A*b)
  have su : u^2*a = A := by unfold u; field_simp; linear_combination sq
  have cu : u^3*b = B := by unfold u; field_simp; linear_combination B * sq
  exact ⟨_, su ▸ cu ▸ l.scale u⟩

lemma link_of_quartic (A B D : K)
    (eA : A = t^2+10*t+5)
    (eB : B = t^2+4*t-1)
    (eD : D = t^2+22*t+125)
    (ne : D ≠ 0)
    (l : Line3 (A*D) (B*D^2) x)
    (y : K) (ye : y * (4*D) = (x-D)^2) : Link y t := by
  unfold Line3 Link at *
  grobner

/-- 5-line and 3-line condition. -/
theorem line (k : Five K) {j : ℚ} (mt : AtFive (j:K) t)
    (ha : a ≠ 0) (hb : b ≠ 0) (hj : j * (a^3-b^2) = 1728*a^3)
    (l : Line3 a b x) : Four j := by
  have nj : j ≠ 0 := by rintro rfl; simp [ha] at hj
  let A := t^2+10*t+5
  let B := t^2+4*t-1
  let D := t^2+22*t+125
  have d : 0 < D := by unfold D; nlinarith [sq_nonneg (t+11)]
  have rel : A^3 - B^2*D = 1728*t := by unfold A B D; ring
  have e : j * ((A*D)^3-(B*D^2)^2) = 1728*(A*D)^3 := by
    change _ = A^3 at mt
    linear_combination (j:K)*D^3*rel + 1728*D^3*mt
  obtain ⟨z,hz⟩ := twist ha hb hj e l
  exact Link.four k (link_of_quartic A B D rfl rfl rfl d.ne' hz
    ((z-D)^2/(4*D)) (div_mul_cancel₀ _ (by positivity))) (by positivity) nj mt

end Intersection

/-- Vieta-type relations on a pair of distinct roots of the 3 equation. -/
structure Pair3 (a b s w : K) : Prop where
  sum : s^3 - 2*s*w - 6*a*s + 8*b = 0
  prod : w^2 - s^2*w + 6*a*w - 3*a^2 = 0

lemma Line3.pair {a b x y : K} (lx : Line3 a b x) (ly : Line3 a b y)
    (ne : x ≠ y) : Pair3 a b (x+y) (x*y) := by
  unfold Line3 at *
  constructor
  · apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination lx - ly
  · apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination x * ly - y * lx

lemma Pair3.cube [CharZero K] {a b s w : K} (h : Pair3 a b s w) :
    (a-s^2/4)^3 = a^3-b^2 := by
  obtain ⟨hs,hw⟩ := h
  grobner

lemma nonsquare_prime (p : ℕ) [Fact p.Prime] : ¬ IsSquare (p : ℚ) := by
  intro h
  have := v_sq h p
  rw [v_datum] at this
  simp at this

lemma Line3.second {a b x : ℚ} (h : Line3 a b x) (ha : a ≠ 0) : b ≠ 0 := by
  rintro rfl
  unfold Line3 at h
  have : IsSquare (3:ℚ) := by
    refine ⟨(x^2-3*a)/(2*a), ?_⟩
    field_simp
    linear_combination -h
  exact nonsquare_prime 3 (by simpa using this)

lemma Pair3.second {a b s w : ℚ} (h : Pair3 a b s w) (ha : a ≠ 0) : b ≠ 0 := by
  rintro rfl
  have eq := h.cube
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at eq
  have := (Odd.strictMono_pow (by decide : Odd 3)).injective eq
  have es : s = 0 := by simpa using this
  subst s
  have : IsSquare (3:ℚ) := by
    refine ⟨(w+3*a)/(2*a), ?_⟩
    field_simp
    linear_combination -h.prod
  exact nonsquare_prime 3 (by simpa using this)

lemma Pair3.parameter {a b s w j : ℚ} (h : Pair3 a b s w) (ha : a ≠ 0)
    (hj : j * (a^3-b^2) = 1728*a^3) :
    ∃ k : ℚ, k ≠ 0 ∧ j = k^3 ∧ IsSquare (k^2+12*k+144) := by
  let D := a-s^2/4
  have cube : D^3 = a^3-b^2 := h.cube
  rw [← cube] at hj
  have nd : D ≠ 0 := fun e => by rw [e] at hj; simp [ha] at hj
  have ns : s ≠ 0 := by
    rintro rfl
    exact h.second ha (by simpa using h.sum)
  have rel : 4*b^2 = s^2*(a^2+a*D+D^2) := by
    unfold D at *
    linear_combination 4*cube
  refine ⟨12*a/D, by simp [ha,nd], ?_, 24*b/(s*D), ?_⟩
  · field_simp; linear_combination hj
  · field_simp; grobner

namespace Intersection

/-- u is a cube root of t. -/
def Param (k u : K) : Prop :=
  k*u = u^6 + 10*u^3 + 5

def Bridge (u h : K) : Prop :=
  4*(h+4)*u^2 + 4*(h+16)*u - h^2 - 12*h + 64 = 0

variable [LinearOrder K] [IsStrictOrderedRing K]
variable {k t u h x : K}

lemma param (nk : k ≠ 0) (mt : AtFive (k^3) t) : ∃ u, Param k u := by
  let u := (t^2+10*t+5)/k
  have e : k*u = t^2+10*t+5 := mul_div_cancel₀ _ nk
  unfold AtFive at mt
  have eu : u^3 = t := by
    apply mul_left_cancel₀ (pow_ne_zero 3 nk)
    rw [← mul_pow, e, mt]
  exact ⟨u, by unfold Param; rw [e,← eu]; ring⟩

lemma Param.ne (p : Param k u) : u ≠ 0 := by rintro rfl; norm_num [Param] at p

lemma Param.bridge (p : Param k u) (sq : IsSquare (k^2+12*k+144)) : ∃ h, Bridge u h := by
  let D := u^4-u^3+2*u^2+u+1
  have nd : D ≠ 0 := by
    dsimp [D]
    nlinarith [sq_nonneg (2*u^2-u), sq_nonneg (u+1)]
  obtain ⟨r,hr⟩ := sq
  let v := r*u/D
  have eq : v^2 = u^4 + 2*u^3-u^2+10*u+25 := by
    dsimp [v]
    rw [div_pow, div_eq_iff (pow_ne_zero _ nd)]
    unfold D
    unfold Param at p
    linear_combination -u^2*hr + (k*u+(u^6+10*u^3+5)+12*u)*p
  refine ⟨2*(v+u^2+u-1)-4, ?_⟩
  unfold Bridge
  linear_combination -4*eq

lemma Bridge.square (b : Bridge u h) (ne : h ≠ 0) (e : x*h = (h+1)*(h+16)) :
    IsSquare x ∧ IsSquare (x*(x-9)*(x-25)) := by
  have sx : IsSquare x := by
    refine ⟨(2*(h+4)*u+h+16)/h, ?_⟩
    field_simp
    unfold Bridge at b
    linear_combination h*e - (h+4)*b
  rw [mul_assoc]
  refine ⟨sx, sx.mul ⟨(h^2-16)/h, ?_⟩⟩
  field_simp
  grobner

variable (F : Five K)
include F

/-- A square cannot have either of the two quadratic types in the list. -/
lemma not_norm {d : K} (sx : IsSquare x) (nd : d ≠ 0) (fix : F.tau d = d)
    (h : x * F.tau x = d^2 * 5) : False := by
  obtain ⟨z,rfl⟩ := sx
  have eq : (z * F.tau z)^2 = (d*F.s)^2 := by
    rw [mul_pow d,F.sq, ← h,map_mul]; ring
  have nv : d*F.s ≠ 0 := by
    have : F.s ≠ 0 := fun e => by have := F.sq; rw [e] at this; norm_num at this
    exact mul_ne_zero nd this
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
  · have := congrArg F.tau e
    rw [map_mul,map_mul,F.invol,fix,F.neg] at this
    exact nv (by linarith)
  · have := congrArg F.tau e
    rw [map_neg,map_mul,map_mul,F.invol,fix,F.neg] at this
    exact nv (by linarith)

lemma Bridge.list (b : Bridge u h) (ne : h ≠ 0) (e : x*h = (h+1)*(h+16)) :
    x = 0 ∨ x = 9 ∨ x = 25 ∨ x = 5 ∨ x = 45 := by
  obtain ⟨s,t⟩ := b.square ne e
  have := F.list t
  have h₁ : x^2-30*x+45 ≠ 0 := fun q =>
    not_norm F s (d := 3) (by norm_num) (by rw [map_ofNat])
      (by rw [trace30 F q]; linear_combination -q)
  have h₂ : x^2-150*x+1125 ≠ 0 := fun q =>
    not_norm F s (d := 15) (by norm_num) (by rw [map_ofNat])
      (by rw [trace150 F q]; linear_combination -q)
  tauto

/-- Substituting into the bridge gives just four possibilities
(counting conjugate roots as one). -/
lemma Bridge.elim (b : Bridge u h) (nu : u ≠ 0) :
    (u+2)*(2*u+5)*((u^2-5)*(u^2+5*u+5)) = 0 := by
  by_cases ne : h = 0
  · subst h; unfold Bridge at b; grobner
  obtain ⟨x,e⟩ : ∃ x, x*h=(h+1)*(h+16) := ⟨_, div_mul_cancel₀ _ ne⟩
  have l := b.list F ne e
  unfold Bridge at b
  rcases l with rfl|rfl|rfl|rfl|rfl <;> grobner

lemma Bridge.param (b : Bridge u h) (p : Param k u) (fix : F.tau k = k) :
    k = 11/2 ∨ k = -1189/32 := by
  have e := b.elim F p.ne
  clear b
  simp only [mul_eq_zero] at e
  unfold Param at p
  have q := congrArg F.tau p
  simp only [map_mul, map_ofNat, map_add, map_pow, fix] at q
  rcases e with (e|e)|e|e
  · left; grobner
  · right; grobner
  · rw [trace_relation F u 0 1 (map_zero _) (map_one _) (by linear_combination e)] at q
    exfalso
    grobner
  · rw [trace_relation F u (-5/2) (1/2) (by simp [map_ofNat])
      (by simp [map_ofNat]) (by linear_combination e)] at q
    exfalso
    grobner

/-- 5-line and unordered pair of 3-lines. -/
theorem pair {a b s w j : ℚ} (mt : AtFive (j:K) t) (ha : a ≠ 0)
    (hj : j * (a^3-b^2) = 1728*a^3) (l : Pair3 a b s w) : Two j := by
  obtain ⟨k,nk,rfl,r,eq⟩ := l.parameter ha hj
  push_cast at mt
  obtain ⟨u,p⟩ := param (Rat.cast_ne_zero.mpr nk) mt
  obtain ⟨h,b⟩ := p.bridge ⟨r, by exact_mod_cast eq⟩
  rcases b.param F p (map_ratCast ..) with e|e
  · left; congr 1; apply Rat.cast_injective (α := K); push_cast; exact e
  · right; congr 1; apply Rat.cast_injective (α := K); push_cast; exact e

end Intersection


/-! ## Cubic behavior of the six cases -/

/-- Discriminant of our short equation. -/
def dis {R : Type} [CommRing R] (a b : R) := 1728 * (a^3 - b^2)

/-- Desired real place and transitivity. -/
structure SThree (a b : ℚ) : Prop where
  negative : dis a b < 0
  noRoot (x : ℚ) : x^3 - 3*a*x + 2*b ≠ 0

/-- Sign field not inside 2-power cyclotomy. -/
structure Firm (a b : ℚ) : Prop extends SThree a b where
  minus : ¬ IsSquare (-dis a b)
  twice : ¬ IsSquare (-2*dis a b)

/-- After translating to move a root x to 0, the equation
becomes v²=u³+Au²+Bu (A=3x, B=3(x²-a)). -/
lemma at_two [CharZero K] {j a b x A B : K} (ne : a^3-b^2 ≠ 0)
    (hj : j * (a^3-b^2) = 1728*a^3) (hx : x^3 - 3*a*x + 2*b = 0)
    (ea : A = 3*x) (eb : B = 3*(x^2-a)) :
    B ≠ 0 ∧ (let z := 16*(A^2-4*B)/B; j*z = (z+16)^3) := by
  have bn : B ≠ 0 := by grobner
  refine ⟨bn,?_⟩
  dsimp
  field_simp
  grobner

variable {j a b : ℚ}

private lemma mod3 (he : (j.num : ZMod 3) = j.den)
    (hd : (j.den : ZMod 3) ≠ 0)
    {z : ℚ} (e : j*z = (z+16)^3) : False := by
  rw [← j.num_div_den, ← z.num_div_den] at e
  field_simp at e
  have h : j.num * z.num * (z.den:ℤ)^2 = (z.num + 16*(z.den:ℤ))^3 * (j.den:ℤ) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination e
  have c := z.isCoprime_num_den.map (Int.castRingHom (ZMod 3))
  have t := congrArg (Int.castRingHom (ZMod 3)) h
  simp only [Int.coe_castRingHom, Int.cast_natCast] at c
  simp only [Int.coe_castRingHom] at t
  push_cast at t
  rw [he] at t
  have f : z.num * (z.den:ZMod 3)^2 = ((z.num:ZMod 3) + 16*z.den)^3 := by
    apply mul_left_cancel₀ hd
    linear_combination t
  obtain ⟨a,b⟩ := (show ∀ n d : ZMod 3, n*d^2 = (n+16*d)^3 → n=0 ∧ d=0 by decide)
    _ _ f
  simp [a,b] at c

lemma Two.minus (h : Two j) :
    ¬ IsSquare (-(j-1728)) ∧ ¬ IsSquare (-2*(j-1728)) := by
  rw [Rat.isSquare_iff, Rat.isSquare_iff]
  rcases h with rfl|rfl <;> decide +kernel

lemma dis_factor (ne : a^3-b^2 ≠ 0) (hj : j * (a^3-b^2) = 1728*a^3) :
    j-1728 = dis a b * (b/(a^3-b^2))^2 := by
  unfold dis
  field_simp
  linear_combination hj

theorem six_sthree (h : Four j ∨ Two j) (ne : a^3-b^2 ≠ 0)
    (hj : j * (a^3-b^2) = 1728*a^3) : SThree a b := by
  obtain ⟨l,e,d⟩ : j < 1728 ∧ (j.num : ZMod 3) = j.den ∧ (j.den : ZMod 3) ≠ 0 := by
    rcases h with (rfl|rfl|rfl|rfl)|rfl|rfl <;> decide +kernel
  have := sub_neg.mpr l
  rw [dis_factor ne hj] at this
  exact ⟨lt_of_not_ge (fun ge => this.not_ge (mul_nonneg ge (sq_nonneg _))),
    fun _ hx => mod3 e d (at_two ne hj hx rfl rfl).2⟩

theorem Two.firm (h : Two j) (ne : a^3-b^2 ≠ 0)
    (hj : j * (a^3-b^2) = 1728*a^3) : Firm a b :=
  ⟨six_sthree (.inr h) ne hj,
    fun s => h.minus.1 (by rw [dis_factor ne hj, ← neg_mul]; exact s.mul (IsSquare.sq _)),
    fun s => h.minus.2 (by rw [dis_factor ne hj, ← mul_assoc]; exact s.mul (IsSquare.sq _))⟩

theorem firm_zero (hb : b ≠ 0) (nr : ∀ x : ℚ, x^3 + 2*b ≠ 0) : Firm 0 b := by
  obtain ⟨n,m⟩ : ¬ IsSquare (1728:ℚ) ∧ ¬ IsSquare (3456:ℚ) := by
    rw [Rat.isSquare_iff, Rat.isSquare_iff]
    decide +kernel
  refine ⟨⟨?_, fun x => by simpa using nr x⟩, fun s => n ?_, fun s => m ?_⟩
  · unfold dis; nlinarith [sq_pos_of_ne_zero hb]
  · rw [show 1728 = -dis 0 b / b^2 by unfold dis; field_simp; ring]
    exact s.div (IsSquare.sq _)
  · rw [show 3456 = -2*dis 0 b / b^2 by unfold dis; field_simp; ring]
    exact s.div (IsSquare.sq _)

end OAI.NumberTheory.Transcendence.Modularity.Switch
