module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Principal
public import Mathlib.RingTheory.Perfection

/-!
# The tilt, including degenerate rings

Foundations for P1 finite and relative period coefficients.
`Tilt` parallels Mathlib's pre-tilt but functorially includes
the zero ring (and doesn't require a Fact instance tied to a ring).
`FontaineBase` describes rings our period coefficient constructions
will take as inputs; we allow non-complete rings. `Cyclo` is a
transportable choice of compatible roots. `FontaineBase.tiltKernel`
prepares the calculation of the kernel generator after making theta.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

variable {p : ℕ} {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Reduction mod a natural number (not necessarily prime). -/
def Red (p : ℕ) (R : Type*) [CommRing R] := ModP R p
deriving CommRing

namespace Red

def of (p : ℕ) (R : Type*) [CommRing R] : R →+* Red p R :=
  Ideal.Quotient.mk _

lemma eql {x y : R} : of p R x = of p R y ↔ (p : R) ∣ x-y :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

lemma zero {x : R} : of p R x = 0 ↔ (p : R) ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

lemma surj (p : ℕ) (R : Type*) [CommRing R] : Function.Surjective (of p R) :=
  Ideal.Quotient.mk_surjective

lemma kill (p : ℕ) (R : Type*) [CommRing R] : (p : Red p R) = 0 := by
  rw [← map_natCast (of p R) p]
  exact zero.mpr dvd_rfl

def lift (f : R →+* S) (h : (p : S) = 0) : Red p R →+* S :=
  Ideal.Quotient.lift _ f (by
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul,map_natCast,h,zero_mul])

lemma lift_of (f : R →+* S) (h : (p : S) = 0) (x : R) :
    lift f h (of p R x) = f x := by rfl

def map (p : ℕ) (f : R →+* S) : Red p R →+* Red p S :=
  lift ((of p S).comp f) (kill p S)

lemma map_of (p : ℕ) (f : R →+* S) (x : R) :
    map p f (of p R x) = of p S (f x) := by rfl

lemma map_id (p : ℕ) (x : Red p R) : map p (RingHom.id R) x = x := by
  obtain ⟨_,rfl⟩ := surj p R x; rfl

lemma map_comp (p : ℕ) (g : S →+* T) (f : R →+* S) (x : Red p R) :
    map p (g.comp f) x = map p g (map p f x) := by
  obtain ⟨_,rfl⟩ := surj p R x; rfl

instance [Fact p.Prime] [Fact ¬ IsUnit (p : R)] : CharP (Red p R) p :=
  inferInstanceAs (CharP (ModP R p) p)

lemma sub (h : IsUnit (p : R)) : Subsingleton (Red p R) := by
  constructor
  intro x y
  obtain ⟨_,rfl⟩ := surj p R x
  obtain ⟨_,rfl⟩ := surj p R y
  exact eql.mpr (h.dvd)

lemma map_complete (p : ℕ) (R : Type*) [CommRing R] :
    Function.Bijective (map p (PadicFinish.of p R)) := by
  constructor
  · intro x y h
    obtain ⟨a,rfl⟩ := surj p R x
    obtain ⟨b,rfl⟩ := surj p R y
    rw [map_of,map_of,eql,← map_sub] at h
    rw [eql]
    simpa only [pow_one] using PadicFinish.reflect (n := 1) (by simpa using h)
  · intro y
    obtain ⟨z,rfl⟩ := surj _ _ y
    obtain ⟨x,hx⟩ := PadicFinish.dense z 1
    rw [pow_one] at hx
    exact ⟨of p R x, by rw [map_of]; exact (eql.mpr hx).symm⟩

end Red

variable [Fact p.Prime]

private def seqRing (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    Subring (ℕ → Red p R) where
  carrier := {x | ∀ n, x (n+1) ^ p = x n}
  add_mem' := by
    intro x y hx hy n
    change (x (n+1) + y (n+1))^p = x n + y n
    by_cases h : IsUnit (p : R)
    · exact (Red.sub h).allEq _ _
    let : Fact ¬ IsUnit (p : R) := ⟨h⟩
    rw [add_pow_char,hx n,hy n]
  mul_mem' := by
    intro x y hx hy n
    change (x (n+1) * y (n+1))^p = x n * y n
    rw [mul_pow,hx n,hy n]
  one_mem' := fun _ => one_pow p
  zero_mem' := fun _ => zero_pow (Fact.out (p := p.Prime)).ne_zero
  neg_mem' := by
    intro x hx n
    by_cases h : IsUnit (p : R)
    · exact (Red.sub h).allEq _ _
    let : Fact ¬ IsUnit (p : R) := ⟨h⟩
    change frobenius _ p (-(x (n+1))) = -(x n)
    rw [map_neg,frobenius_def,hx n]

def Tilt (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] := ↥(seqRing p R)
deriving CommRing

namespace Tilt

def atN (n : ℕ) : Tilt p R →+* Red p R where
  toFun x := x.1 n
  map_one' := rfl
  map_mul' := by intros; rfl
  map_zero' := rfl
  map_add' := by intros; rfl

lemma ext {x y : Tilt p R} (h : ∀ n, atN n x = atN n y) : x = y :=
  Subtype.ext (funext h)

lemma rule (n : ℕ) (x : Tilt p R) : atN (n+1) x ^ p = atN n x :=
  x.2 n

def seq (x : ℕ → Red p R) (hx : ∀ n, x (n+1)^p = x n) : Tilt p R := ⟨x,hx⟩

lemma at_seq (n : ℕ) (x : ℕ → Red p R) (hx) : atN n (seq x hx) = x n := by rfl

instance [Fact ¬ IsUnit (p : R)] : CharP (Tilt p R) p where
  cast_eq_zero_iff n := by
    constructor
    · intro hn
      have := congrArg (atN 0) hn
      rw [map_natCast,map_zero,CharP.cast_eq_zero_iff _ p] at this
      exact this
    · intro hn
      apply ext
      intro i
      rwa [map_natCast,map_zero,CharP.cast_eq_zero_iff _ p]

lemma sub (h : IsUnit (p : R)) : Subsingleton (Tilt p R) :=
  ⟨fun _ _ => ext fun _ => (Red.sub h).allEq _ _⟩

def shift (k : ℕ) : Tilt p R →+* Tilt p R where
  toFun x := seq (fun n => atN (k+n) x) (fun _ => rule _ _)
  map_one' := by apply ext; intro; rfl
  map_zero' := by apply ext; intro; rfl
  map_mul' := by intros; apply ext; intro; rfl
  map_add' := by intros; apply ext; intro; rfl

lemma at_shift (n k : ℕ) (x : Tilt p R) : atN n (shift k x) = atN (k+n) x := by rfl

lemma shift_zero (x : Tilt p R) : shift 0 x = x :=
  ext fun _ => by rw [at_shift,zero_add]

lemma shift_succ_pow (k) (x : Tilt p R) : shift (k+1) x ^ p = shift k x :=
  ext fun n => by
    rw [map_pow,at_shift,show k+1+n=k+n+1 by omega,rule,at_shift]

lemma shift_one_pow (x : Tilt p R) : shift 1 x ^ p = x :=
  (shift_succ_pow 0 x).trans (shift_zero x)

instance : PerfectRing (Tilt p R) p :=
  ⟨Function.bijective_iff_has_inverse.mpr
    ⟨shift 1, fun x => (map_pow ..).trans (shift_one_pow x), shift_one_pow⟩⟩

def fr : Tilt p R ≃+* Tilt p R where
  toFun x := x ^ p
  invFun := shift 1
  left_inv x := (map_pow ..).trans (shift_one_pow x)
  right_inv := shift_one_pow
  map_mul' := fun _ _ => mul_pow ..
  map_add' := by
    intro
    by_cases h : IsUnit (p : R)
    · intro; exact (sub h).allEq _ _
    let : Fact ¬ IsUnit (p : R) := ⟨h⟩
    exact fun _ => add_pow_char ..

lemma fr_eq (x : Tilt p R) : fr x = x ^ p := by rfl

def map (p : ℕ) [Fact p.Prime] (f : R →+* S) : Tilt p R →+* Tilt p S where
  toFun x := seq (fun n => Red.map p f (atN n x)) (fun n => by rw [← map_pow,rule])
  map_one' := ext fun n => by change Red.map p f (atN n 1) = _; simp
  map_zero' := ext fun n => by change Red.map p f (atN n 0) = _; simp
  map_mul' x y := ext fun n => by
    change Red.map p f (atN n (x*y)) = Red.map p f (atN n x) * Red.map p f (atN n y)
    rw [map_mul,map_mul]
  map_add' x y := ext fun n => by
    change Red.map p f (atN n (x+y)) = Red.map p f (atN n x) + Red.map p f (atN n y)
    rw [map_add,map_add]

lemma at_map (n) (f : R →+* S) (x : Tilt p R) :
    atN n (map p f x) = Red.map p f (atN n x) := by rfl

lemma shift_map (n) (f : R →+* S) (x : Tilt p R) : shift n (map p f x) = map p f (shift n x) :=
  ext fun _ => by rw [at_shift,at_map,at_map,at_shift]

lemma map_id (x : Tilt p R) : map p (RingHom.id R) x = x :=
  ext fun _ => by rw [at_map, Red.map_id]

lemma map_comp (g : S →+* T) (f : R →+* S) (x : Tilt p R) :
    map p (g.comp f) x = map p g (map p f x) :=
  ext fun _ => by rw [at_map,at_map,at_map,Red.map_comp]

def tilt (x : ℕ → R) (hx : ∀ n, x (n+1)^p = x n) : Tilt p R :=
  seq (fun n => Red.of p _ (x n)) (fun n => by rw [← map_pow,hx])

lemma at_tilt (n) (x : ℕ → R) (hx : ∀ n, x (n+1)^p = x n) :
    atN n (tilt x hx) = Red.of p R (x n) := by rfl

/-- Identification with mathlib's pre-tilt (when it is available). -/
def pre [Fact ¬ IsUnit (p : R)] : Tilt p R ≃+* PreTilt R p where
  toFun x := ⟨x.1,x.2⟩
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' := by intros; rfl
  map_add' := by intros; rfl

def _root_.OAI.NumberTheory.Transcendence.Deep.Red.mathlib : Red p R ≃+* ModP R p :=
  RingEquiv.refl _

lemma pre_at [Fact ¬ IsUnit (p : R)] (x : Tilt p R) (n) :
    PreTilt.coeff n (pre x) = Red.mathlib (atN n x) := by rfl

end Tilt

omit [Fact p.Prime] in
lemma Red.mathlib_of (x : R) : Red.mathlib (of p R x) = Ideal.Quotient.mk _ x := by rfl

/-- Choice of a compatible system of roots of unity. Use the polynomial,
not a nonvanishing condition; this pushes forward along any ring map. -/
structure Cyclo (p : ℕ) (R : Type*) [CommRing R] where
  z : ℕ → R
  start : z 0 = 1
  compat (n : ℕ) : z (n+1) ^ p = z n
  primitive : ∑ i ∈ Finset.range p, z 1 ^ i = 0

namespace Cyclo

omit [Fact p.Prime] in
lemma ext {e d : Cyclo p R} (h : ∀ n, e.z n = d.z n) : e = d := by
  obtain ⟨z,_⟩ := e
  obtain ⟨w,_⟩ := d
  have : z = w := funext h; cases this; rfl

omit [Fact p.Prime] in
lemma pow_root (e : Cyclo p R) (n : ℕ) : e.z n ^ (p^n) = 1 := by
  induction n with
  | zero => simpa using e.start
  | succ n ih => rw [pow_succ',pow_mul,e.compat,ih]

@[expose] def map (e : Cyclo p R) (f : R →+* S) : Cyclo p S where
  z n := f (e.z n)
  start := by rw [e.start,map_one]
  compat n := by rw [← map_pow,e.compat]
  primitive := by rw [← map_zero f, ← e.primitive, map_sum]; simp only [map_pow]

def tilt (e : Cyclo p R) : Tilt p R :=
  Tilt.tilt e.z e.compat

lemma tilt_map (e : Cyclo p R) (f : R →+* S) : (e.map f).tilt = Tilt.map p f e.tilt :=
  Tilt.ext fun _ => by unfold tilt; rw [Tilt.at_map,Tilt.at_tilt,Tilt.at_tilt,Red.map_of]; rfl

end Cyclo

/-- Rings for integral period coefficients. They need not be complete or
nontrivial. Typical examples are absolutely integrally closed valuation
rings in mixed characteristic. -/
class FontaineBase (p : ℕ) (R : Type*) [CommRing R] : Prop where
  regular : IsRegular (p : R)
  surj : ∀ x : R, ∃ y : R, (p : R) ∣ x - y ^ p
  closed : ∀ (x : R) (n : ℕ), (p : R)^(p^n) ∣ x^(p^n) → (p : R) ∣ x
  cyclo : Nonempty (Cyclo p R)

variable [hb : FontaineBase p R]

namespace FontaineBase

instance : FontaineBase p (PadicFinish p R) where
  regular := PadicFinish.regular hb.regular
  surj x := by
    obtain ⟨z,hz⟩ := PadicFinish.dense x 1
    rw [pow_one] at hz
    obtain ⟨y,hy⟩ := hb.surj z
    exact ⟨PadicFinish.of p R y, PA.tri hz
      (by simpa only [map_natCast,map_sub,map_pow] using map_dvd (PadicFinish.of p R) hy)⟩
  closed x n hx := by
    obtain ⟨z,hz⟩ := PadicFinish.dense x (p^n)
    have hpow : (p : R)^(p^n) ∣ z^(p^n) :=
      PadicFinish.reflect (by
        rw [map_pow]
        simpa only [sub_add_cancel] using dvd_add ((PA.rev hz).trans
          (sub_dvd_pow_sub_pow _ _ (p^n))) hx)
    have hz' : (p : PadicFinish p R) ∣ PadicFinish.of p R z := by
      simpa only [map_natCast] using map_dvd (PadicFinish.of p R) (hb.closed z n hpow)
    have hp := pow_ne_zero n (Fact.out (p := p.Prime)).ne_zero
    simpa only [sub_add_cancel] using dvd_add ((dvd_pow_self _ hp).trans hz) hz'
  cyclo := ⟨hb.cyclo.some.map (PadicFinish.of p R)⟩

lemma tilt_surj : Function.Surjective (Tilt.atN (p:=p) (R:=R) 0) := by
  have H : ∀ x : Red p R, ∃ y : Red p R, y ^ p = x := by
    intro x
    obtain ⟨a,rfl⟩ := Red.surj p R x
    obtain ⟨b,hb⟩ := hb.surj a
    exact ⟨Red.of p R b, (by rw [← map_pow]; exact (Red.eql.mpr hb).symm)⟩
  intro x
  choose f hf using H
  exact ⟨Tilt.seq (fun n => f^[n] x) (fun n => by rw [Function.iterate_succ_apply', hf]),
    by rw [Tilt.at_seq]; rfl⟩

end FontaineBase

namespace FontaineBase

omit [Fact p.Prime] hb in
private lemma regular_left {a b : PadicFinish p R} (ha : IsLeftRegular a) (h : b ∣ a) :
    IsLeftRegular b := by
  obtain ⟨u,h⟩ := h
  rw [mul_comm] at h
  intro x y e
  change b*x = b*y at e
  apply ha
  change a*x = a*y
  rw [h,mul_assoc,mul_assoc,e]

private lemma dvd_root {a b : PadicFinish p R} {n : ℕ}
    (h₁ : (p : PadicFinish p R) ∣ b ^ (p^n))
    (h₂ : b ^ (p^n) ∣ (p : PadicFinish p R))
    (ha : (p : PadicFinish p R) ∣ a ^ (p^n)) : b ∣ a := by
  obtain ⟨q,hq⟩ : ∃ q, p^n = q+1 :=
    Nat.exists_eq_succ_of_ne_zero (pow_ne_zero n (Fact.out (p := p.Prime)).ne_zero)
  have hd : (p : PadicFinish p R) ∣ b^q * a :=
    FontaineBase.closed _ n (by
      rw [mul_pow,pow_right_comm b q]
      simpa only [← pow_succ,hq] using mul_dvd_mul (pow_dvd_pow_of_dvd h₁ q) ha)
  replace hd := h₂.trans hd
  rw [hq,pow_succ] at hd
  have br : IsLeftRegular b :=
    regular_left (PadicFinish.regular hb.regular).left
      ((dvd_pow_self _ (by omega : p^n ≠ 0)).trans h₂)
  obtain ⟨x,hx⟩ := hd
  exact ⟨x, (br.pow q) (hx.trans (mul_assoc ..))⟩

/-- Kernel criterion on the tilt. -/
lemma tiltKernel (sharp : Tilt p R →* PadicFinish p R)
    (hc : ∀ x, Red.of p _ (sharp x) = Red.map p (PadicFinish.of p R) (Tilt.atN 0 x))
    {b : Tilt p R} (h₁ : (p : PadicFinish p R) ∣ sharp b)
    (h₂ : sharp b ∣ (p : PadicFinish p R)) :
    IsLeftRegular b ∧ ∀ x, Tilt.atN 0 x = 0 → b ∣ x := by
  let L (x : Tilt p R) (n : ℕ) := sharp (Tilt.shift n x)
  have ln x n : Red.of p _ (L x n) = Red.map p (PadicFinish.of p R) (Tilt.atN n x) := by
    unfold L; rw [hc,Tilt.at_shift,add_zero]
  have lm x y n : L (x*y) n = L x n * L y n := by simp only [L,map_mul]
  have lp x n : L x (n+1) ^ p = L x n := by
    simp only [L,← map_pow sharp,Tilt.shift_succ_pow]
  have lp' x n : L x n ^ (p^n) = sharp x := by
    induction n with
    | zero => simp [L, Tilt.shift_zero]
    | succ n ih => rw [pow_succ',pow_mul,lp,ih]
  have br n : IsLeftRegular (L b n) := by
    apply regular_left (PadicFinish.regular hb.regular).left
    apply dvd_trans _ h₂
    rw [← lp' _ n]
    exact dvd_pow_self _ (pow_ne_zero n (Fact.out (p := p.Prime)).ne_zero)
  obtain ⟨inj,sj⟩ := Red.map_complete p R
  constructor
  · intro x y e
    change b*x = b*y at e
    apply Tilt.ext
    intro n
    have he : L x n = L y n := by
      apply br n
      change L b n * _ = _
      rw [← lm,e,lm]
    exact inj (by rw [← ln,← ln,he])
  · intro x hx
    have hx' : (p : PadicFinish p R) ∣ sharp x :=
      Red.zero.mp (by rw [hc,hx,map_zero])
    have hd (n) : L b n ∣ L x n :=
      dvd_root (n:=n) (by rwa [lp']) (by rwa [lp']) (by rwa [lp'])
    choose y hy using hd
    have yp n : y (n+1)^p = y n := by
      apply br n
      change L b n * _ = L b n * _
      rw [← hy n,← lp b n,← mul_pow,← hy,lp]
    choose z hz using fun n => sj (Red.of p _ (y n))
    have zp n : z (n+1) ^ p = z n :=
      inj (by rw [map_pow,hz,← map_pow,yp,hz])
    refine ⟨Tilt.seq z zp, Tilt.ext fun n => inj ?_⟩
    rw [map_mul, Tilt.at_seq,map_mul,hz,← ln,← ln,hy,map_mul]

end FontaineBase

end

end OAI.NumberTheory.Transcendence.Deep
