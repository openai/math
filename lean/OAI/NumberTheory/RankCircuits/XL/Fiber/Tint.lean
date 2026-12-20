module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Heart
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Recover

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

inductive Tint (m : Span X) : X → X → Prop
  | base {a b} : a ≠ 0 → b ≠ 0 → a / b - 1 ∈ m → Tint m a b
  | symm {a b} : Tint m a b → Tint m b a
  | trans {a b c} : Tint m a b → Tint m b c → Tint m a c
  | mul {a b c d} : Tint m a b → Tint m c d → Tint m (a * c) (b * d)

lemma puff_ne (g : CX) {a : X} (ha : a ≠ 0) : g • a ≠ 0 := by
  intro h
  apply ha
  rw [← inv_smul_smul g a,h,smul_zero]

lemma puff_div (g : CX) (a b : X) : g • (a/b) = g • a / g • b :=
  map_div₀ (companion g) a b

namespace Tint

variable {R m : Span X} {a b c d : X}

private lemma nz (h : Tint m a b) : a ≠ 0 ∧ b ≠ 0 := by
  induction h with
  | base x y => exact ⟨x,y⟩
  | symm _ x => exact x.symm
  | trans _ _ x y => exact ⟨x.1,y.2⟩
  | mul _ _ x y => exact ⟨mul_ne_zero x.1 y.1,mul_ne_zero x.2 y.2⟩

lemma left (h : Tint m a b) : a ≠ 0 := h.nz.1
lemma right (h : Tint m a b) : b ≠ 0 := h.nz.2

lemma make (r : Local R m) (h : a / b - 1 ∈ m) : Tint m a b :=
  base (by silk) (by silk) h

private lemma pair (r : Local R m) {a b : X} (x : a-1 ∈ m) (y : b-1 ∈ m) :
    a*b-1 ∈ m := by
  rw [← sub_add_sub_cancel (a*b) a, ← mul_sub_one]
  silk

lemma read (h : Tint m a b) (r : Local R m) : a / b - 1 ∈ m := by
  induction h with
  | base _ _ e => exact e
  | symm h e =>
    rw [← inv_div, ← one_div, div_sub_one (div_ne_zero h.left h.right)]
    silk
  | trans h _ x y =>
    rw [← div_mul_div_cancel₀ h.right]
    exact pair r x y
  | mul _ _ x y =>
    rw [mul_div_mul_comm]
    exact pair r x y

lemma refl (ha : a ≠ 0) : Tint m a a := base ha ha (by simp [ha])
lemma one : Tint m 1 1 := refl one_ne_zero

lemma inv (h : Tint m a b) : Tint m a⁻¹ b⁻¹ := by
  convert h.symm.mul (refl (mul_ne_zero (inv_ne_zero h.left) (inv_ne_zero h.right))) using 1
  · rw [mul_comm _ b⁻¹, mul_inv_cancel_left₀ h.right]
  rw [mul_inv_cancel_left₀ h.left]

lemma div (h : Tint m a b) (k : Tint m c d) : Tint m (a/c) (b/d) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]; exact h.mul k.inv

lemma pow (h : Tint m a b) (n : ℕ) : Tint m (a^n) (b^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma cancel (h : Tint m (a * b) (a * c)) : Tint m b c := by
  have ne : a ≠ 0 := left_ne_zero_of_mul h.left
  simpa only [mul_div_cancel_left₀ _ ne] using h.div (refl ne)

lemma ratio (h : Tint m a b) : Tint m (a/b) 1 := by
  simpa only [div_self h.right] using h.div (refl h.right)

lemma mono {m'} (h : Tint m a b) (le : m ≤ m') : Tint m' a b := by
  induction h with
  | base x y e => exact base x y (le e)
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | mul _ _ h k => exact h.mul k

lemma move {m'} {g : CX} (h : Tint m a b) (s : Sends g m m') :
    Tint m' (g • a) (g • b) := by
  induction h with
  | base x y e =>
    refine base (puff_ne _ x) (puff_ne _ y) ?_
    simpa only [smul_sub,smul_one,puff_div] using s e
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | mul _ _ h k =>
    rw [smul_mul',smul_mul']
    exact h.mul k

end Tint

/-- Color group. -/
abbrev Hue := Additive ℂˣ

/-- Map constants in. -/
def dye (u : Hue) := constX (u.toMul : ℂ)

lemma dye_ne (u : Hue) : dye u ≠ 0 :=
  (map_ne_zero _).mpr u.toMul.ne_zero

lemma dye_zero : dye 0 = 1 := map_one _

lemma dye_add (u v : Hue) : dye (u + v) = dye u * dye v :=
  map_mul constX (u.toMul : ℂ) (v.toMul : ℂ)

lemma dye_neg (u : Hue) : dye (-u) = (dye u)⁻¹ := by simp [dye]

lemma dye_pow (u : Hue) (n : ℕ) : dye (n • u) = dye u ^ n := by simp [dye]

lemma dye_injective : Function.Injective dye :=
  fun _ _ h => Additive.toMul.injective (Units.ext (constX.injective h))

variable {n : ℕ} {u : Hue}

/-- Prime-to-q exponent. -/
def Cool (q : Primes) (n : ℕ) := ¬ q.val ∣ n

lemma chill {p : Primes} (h : p ≠ q) (k : ℕ) : Cool q (p.val ^ k) :=
  fun d => h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).mp
    (q.2.dvd_of_dvd_pow d)).symm)

lemma Cool.ne (c : Cool q n) : n ≠ 0 :=
  fun e => c (e ▸ dvd_zero _)

lemma Cool.pos (c : Cool q n) : 0 < n := Nat.pos_of_ne_zero c.ne

lemma Cool.nat (c : Cool q n) : v q n = 1 := by
  obtain ⟨a,b,e⟩ := (q.2.coprime_iff_not_dvd.mpr c).isCoprime
  have : (a : ℂ) * q.val + b * n = 1 := by exact_mod_cast e
  mist only [congrArg (v q) this,v_p_lt_one q]

lemma Cool.snow (c : Cool q n) (h : n • u = 0) :
    (u.toMul : ℂ) ∈ snow q ∧ v q (u.toMul : ℂ) = 1 := by
  have e : (u.toMul : ℂ) ^ n = 1 := by
    simpa using congrArg (fun w : Hue => (w.toMul : ℂ)) h
  exact ⟨roots_away c _ e, by mist only [congrArg (v q) e,c.pos]⟩

lemma dye_tors (h : n • u = 0) : dye u ^ n = 1 := by
  rw [← dye_pow,h,dye_zero]

lemma dyed {x : X} (p : 0 < n) (h : x ^ n = 1) :
    ∃ u, n • u = 0 ∧ x = dye u := by
  obtain ⟨c,rfl⟩ := FieldChart.const_of_alg (x := x)
    (IsAlgebraic.of_pow p (by rw [h]; exact isAlgebraic_one))
  have ne : c ≠ 0 := by
    rintro rfl
    simp [p.ne'] at h
  refine ⟨Additive.ofMul (Units.mk0 c ne), dye_injective ?_, rfl⟩
  rw [dye_pow,dye_zero]; exact h

/-- A local ring suited to graph readings. -/
structure Fine (q : Primes) (K R m : Span X) : Prop where
  safe : Safe K
  le : R ≤ K
  ring : Local R m
  root : RootClosed K R
  snowO {c} : c ∈ snow q → v q c ≤ 1 → constX c ∈ R

namespace Fine

variable {K R m : Span X} {x y : X} (t : Fine q K R m)
include t

lemma snow_unit {c} (hc : c ∈ snow q) (e : v q c = 1) : UnitAt R (constX c) :=
  ⟨(map_ne_zero _).mpr ((v q).pos_iff.mp (e ▸ zero_lt_one)), t.snowO hc e.le, by
    rw [← map_inv₀]
    exact t.snowO (inv_mem hc) (by mist only [e])⟩

lemma nat_unit (c : Cool q n) : UnitAt R (n : X) := by
  rw [← map_natCast constX]
  exact t.snow_unit (natCast_mem _ _) c.nat

lemma dye_unit (c : Cool q n) (h : n • u = 0) : UnitAt R (dye u) :=
  t.snow_unit (c.snow h).1 (c.snow h).2

lemma rigid (c : Cool q n) (h : Tint m x y) (eq : x^n = y^n) : x = y := by
  have : x/y - 1 ∈ (0 : Span X) :=
    depower t.ring (t.nat_unit c) (by silk) (by silk [t.ring]) (h.read t.ring)
      (by rw [div_pow,eq,div_self (pow_ne_zero _ h.right),one_pow,sub_self]
          exact zero_mem _)
  exact (div_eq_one_iff_eq h.right).mp (by silk)

lemma unique (c : Cool q n) {w : Hue} (a : n • u = 0) (b : n • w = 0)
    (h : Tint m (dye u) (dye w)) : u = w :=
  dye_injective (t.rigid c h ((dye_tors a).trans (dye_tors b).symm))

lemma prod {ι : Type*} {s : Finset ι} {f : ι → X} (r : ∀ i ∈ s, f i ∈ R)
    (h : ∏ i ∈ s, f i ∈ m) : ∃ i ∈ s, f i ∈ m := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at h; silk [t.ring]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at h
    simp only [Finset.forall_mem_insert, Finset.exists_mem_insert] at *
    exact (t.ring.prime.prime r.1 (t.ring.box.prod_mem r.2) h).imp_right (ih r.2)

lemma compare (c : Cool q n) (hx : x ∈ K) (hy : y ∈ K) (h : Tint m (x^n) (y^n)) :
    ∃ u, n • u = 0 ∧ Tint m x (y * dye u) := by
  have d := h.read t.ring
  rw [← div_pow] at d
  have a := t.root (show x / y ∈ K by silk [t.safe]) c.pos (by silk [t.ring])
  have : NeZero n := ⟨c.ne⟩
  have e := IsPrimitiveRoot.pow_sub_pow_eq_prod_sub_mul (x/y) 1 c.pos
    ((zeta_primitive n).map_of_injective constX.injective)
  simp only [one_pow,mul_one] at e
  rw [e] at d
  obtain ⟨z,hz,f⟩ := t.prod (fun z hz => by
    obtain ⟨u,hu,rfl⟩ := dyed c.pos ((Polynomial.mem_nthRootsFinset c.pos 1).mp hz)
    exact sub_mem a (t.dye_unit c hu).mem) d
  obtain ⟨u,hu,rfl⟩ := dyed c.pos ((Polynomial.mem_nthRootsFinset c.pos 1).mp hz)
  refine ⟨_,hu,Tint.make t.ring ?_⟩
  rw [← div_div,div_sub_one (dye_ne u)]
  silk [t.ring,t.dye_unit c hu]

lemma dye_mem (c : Cool q n) (h : n • u = 0) : dye u ∈ K :=
  t.le (t.dye_unit c h).mem

end Fine

lemma Tint.twist {m : Span X} {f x : X} (h : Tint m f (x^n)) (e : n • u = 0) :
    Tint m f ((x * dye u)^n) := by rw [mul_pow,dye_tors e,mul_one]; exact h

namespace Fine

variable {K R m l : Span X} {f x y : X} (t : Fine q K R (m+l))
include t

lemma color (c : Cool q n) (hx : x ∈ K) (hy : y ∈ K)
    (a : Tint m f (x^n)) (b : Tint l f (y^n)) :
    ∃ u, n • u = 0 ∧ Tint (m+l) y (x * dye u) :=
  t.compare c hy hx ((b.symm.mono (by silk)).trans (a.mono (by silk)))

lemma align (c : Cool q n) (hx : x ∈ K) (hy : y ∈ K)
    (a : Tint m f (x^n)) (b : Tint l f (y^n)) :
    ∃ z ∈ K, Tint l f (z^n) ∧ Tint (m+l) z x := by
  obtain ⟨u,e,h⟩ := t.compare c hx hy ((a.symm.mono (by silk)).trans (b.mono (by silk)))
  exact ⟨_,t.safe.box.mul_mem hy (t.dye_mem c e),b.twist e,h.symm⟩

end Fine

variable [FiberAPI] {A : Page q}

namespace Page

lemma Point.fine (x : A.Point) : Fine q A.F x.R x.m :=
  ⟨A.safe,x.le,x.ring,A.fabric.rroot x,fun h s => x.constants (A.snowO h s)⟩

abbrev Panel.dust (i : A.Panel) := i.W * ⌜A.z⌝

lemma Panel.fine (i : A.Panel) : Fine q A.F i.W i.dust :=
  ⟨A.safe,i.tick.le,i.tick.ring,i.tick.root,fun h s => i.tick.mem.mpr
    ⟨A.O_le (A.snowO h s), i.sail.bound (A.snowO h s)⟩⟩

lemma Point.edge_fine (x : A.Point) {i : A.Panel} (h : x.R ≤ i.W) :
    Fine q A.F (x.R + i.dust) (x.m + i.dust) :=
  ⟨A.safe, by silk [x.le,i.fine.le,i.fine.ring], edge_local x.ring i.fine.ring h,
    A.fabric.edge_root A.smooth h, fun a b => by silk [x.fine.snowO a b]⟩

lemma dust_le (A : Page q) (s : Sail q) : (A.panel s).dust ≤ s.dust :=
  fun _ h => s.mem_dust.mpr ((A.tick s).vanishes.mp h).2

end Page

omit [FiberAPI] in
lemma safe_all : Safe (⊤ : Span X) :=
  ⟨⟨le_top,le_top⟩,fun _ _ => Span.mem_top _⟩

lemma Sail.fine (s : Sail q) : Fine q ⊤ s.heart s.dust :=
  ⟨safe_all,le_top,s.center_ring,s.heart_root,fun _ e => s.mem_heart.mpr (by rwa [s.const])⟩

lemma Seat.fine (r : Seat q) : Fine q ⊤ r.heart r.dust :=
  ⟨safe_all,le_top,r.center_ring,r.heart_root,fun h e =>
    r.mem_heart.mpr (Filter.Eventually.of_forall fun _ => (Page.Point.fine _).snowO h e)⟩

lemma Seat.OverKnot.edge_fine {r : Seat q} (k : r.OverKnot) (s : Sail q) :
    Fine q ⊤ (r.heart + s.dust) (r.dust + s.dust) :=
  ⟨safe_all,le_top,k.edge s,k.root s,fun h e => by silk [r.fine.snowO h e]⟩

end OAI.NumberTheory.RankCircuits.XL.Fiber
