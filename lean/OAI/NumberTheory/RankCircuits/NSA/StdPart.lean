module
public import OAI.NumberTheory.RankCircuits.NSA.Residue

/- For related functions on finite elements, see `Mathlib.Algebra.Order.Ring.StandardPart`. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Growth

class EmbedStd (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  up : ℝ → K
  mono : StrictMono up
  add (a b : ℝ) : up (a+b) = up a + up b
  mul (a b : ℝ) : up (a*b) = up a * up b
  zero : up 0 = 0
  one : up 1 = 1

instance : EmbedStd ℝˢ where
  up := std
  mono := std_strictMono
  add := std_add
  mul := std_mul
  zero := rfl
  one := rfl

instance (g : Scale) : EmbedStd g.R where
  up := g.ofReal
  mono _ _ h := Scale.R.val_lt.mp (std_strictMono h)
  add a b := Scale.R.val_eq.mp (std_add a b)
  mul a b := Scale.R.val_eq.mp (std_mul a b)
  zero := rfl
  one := rfl

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]

namespace EmbedStd

variable (K) in
abbrev hom : ℝ →+* K where
  toFun := up
  map_zero' := zero
  map_one' := one
  map_add' := add
  map_mul' := mul

lemma ofNat (n : ℕ) [n.AtLeastTwo] : (up (ofNat(n)) : K) = ofNat(n) :=
  map_ofNat (hom K) n
lemma natCast (n : ℕ) : (up (↑n) : K) = ↑n :=
  map_natCast (hom K) n
lemma intCast (n : ℤ) : (up (↑n) : K) = ↑n :=
  map_intCast (hom K) n
lemma ratCast (n : ℚ) : (up (↑n) : K) = ↑n :=
  map_ratCast (hom K) n
lemma neg (a : ℝ) : (up (-a) : K) = -(up a) :=
  map_neg (hom K) a
lemma inv (a : ℝ) : (up (a⁻¹) : K) = (up a)⁻¹ :=
  map_inv₀ (hom K) a
lemma abs (a : ℝ) : (up (|a|) : K) = |(up a)| :=
  by rw [abs_eq_max_neg, abs_eq_max_neg, mono.monotone.map_max, neg]
lemma sub (a b : ℝ) : (up (a-b) : K) = (up a)-(up b) :=
  map_sub (hom K) a b
lemma div (a b : ℝ) : (up (a/b) : K) = (up a)/(up b) :=
  map_div₀ (hom K) a b
lemma pow (a : ℝ) (n : ℕ) : (up (a^n) : K) = (up a)^n :=
  map_pow (hom K) a n
lemma min (a b : ℝ) : (up (min a b) : K) = min (up a) (up b) :=
  mono.monotone.map_min
lemma max (a b : ℝ) : (up (max a b) : K) = max (up a) (up b) :=
  mono.monotone.map_max

lemma eq (a b : ℝ) : (up a : K) = up b ↔ a = b := mono.injective.eq_iff
lemma lt (a b : ℝ) : (up a : K) < up b ↔ a < b := mono.lt_iff_lt
lemma le (a b : ℝ) : (up a : K) ≤ up b ↔ a ≤ b := mono.le_iff_le

lemma bounded (a : ℝ) : (up a : K) ≼ 1 := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt |a| (by norm_num : (1:ℝ)<2)
  refine ⟨n, ?_⟩
  have l := (le (K := K) ..).mpr h.le
  rw [abs, pow, ofNat] at l
  simpa using l

@[trop_trigger up] theorem estimates (a : ℝ) :
    ((up a : K) ≼ 1) ∧ ((up a : K) = 0 ∨ 1 ≼ (up a : K)) := by
  have h := bounded (K := K) (a⁻¹)
  rw [inv] at h
  trop -triggers [bounded (K := K) a]

@[trop_trigger up] lemma hyper (a : ℝ) : up a = std a := rfl
@[trop_trigger up] lemma residue (g : Scale) (a : ℝ) : up a = g.ofReal a := rfl

lemma gap (a b : ℝ) :
    (up a : K) =ₐ[2] up b ↔ (up a : K) = up b := by
  trop [sub (K:=K) a b]

end EmbedStd

namespace St
variable (g : Scale)

lemma cast_zero : g.ofReal (0) = 0 :=
  EmbedStd.zero (K:=g.R)
lemma cast_one : g.ofReal (1) = 1 :=
  EmbedStd.one (K:=g.R)
lemma cast_ofNat (n : ℕ) [n.AtLeastTwo] : g.ofReal (ofNat(n)) = ofNat(n) :=
  EmbedStd.ofNat (K:=g.R) n
lemma cast_natCast (n : ℕ) : g.ofReal (↑n) = ↑n :=
  EmbedStd.natCast (K:=g.R) n
lemma cast_intCast (n : ℤ) : g.ofReal (↑n) = ↑n :=
  EmbedStd.intCast (K:=g.R) n
lemma cast_ratCast (n : ℚ) : g.ofReal (↑n) = ↑n :=
  EmbedStd.ratCast (K:=g.R) n
lemma cast_neg (a : ℝ) : g.ofReal (-a) = -(g.ofReal a) :=
  EmbedStd.neg (K:=g.R) a
lemma cast_inv (a : ℝ) : g.ofReal (a⁻¹) = (g.ofReal a)⁻¹ :=
  EmbedStd.inv (K:=g.R) a
lemma cast_abs (a : ℝ) : g.ofReal (|a|) = |(g.ofReal a)| :=
  EmbedStd.abs (K:=g.R) a
lemma cast_add (a b : ℝ) : g.ofReal (a+b) = (g.ofReal a)+(g.ofReal b) :=
  EmbedStd.add (K:=g.R) a b
lemma cast_mul (a b : ℝ) : g.ofReal (a*b) = (g.ofReal a)*(g.ofReal b) :=
  EmbedStd.mul (K:=g.R) a b
lemma cast_sub (a b : ℝ) : g.ofReal (a-b) = (g.ofReal a)-(g.ofReal b) :=
  EmbedStd.sub (K:=g.R) a b
lemma cast_div (a b : ℝ) : g.ofReal (a/b) = (g.ofReal a)/(g.ofReal b) :=
  EmbedStd.div (K:=g.R) a b
lemma cast_pow (a : ℝ) (n : ℕ) : g.ofReal (a^n) = (g.ofReal a)^n :=
  EmbedStd.pow (K:=g.R) a n
lemma cast_min (a b : ℝ) : g.ofReal (min a b) = min (g.ofReal a) (g.ofReal b) :=
  EmbedStd.min (K:=g.R) a b
lemma cast_max (a b : ℝ) : g.ofReal (max a b) = max (g.ofReal a) (g.ofReal b) :=
  EmbedStd.max (K:=g.R) a b

lemma cast_mono : StrictMono g.ofReal := EmbedStd.mono (K:=g.R)
lemma cast_inj (a b) : g.ofReal a = g.ofReal b ↔ a = b := EmbedStd.eq (K:=g.R) ..
lemma cast_le (a b) : g.ofReal a ≤ g.ofReal b ↔ a ≤ b := EmbedStd.le (K:=g.R) ..
lemma cast_lt (a b) : g.ofReal a < g.ofReal b ↔ a < b := EmbedStd.lt (K:=g.R) ..

@[scoped trop_trigger Scale.ofReal] theorem estimates (a : ℝ) :
    (g.ofReal a ≼ 1) ∧ (g.ofReal a = 0 ∨ 1 ≼ g.ofReal a) :=
  EmbedStd.estimates (K:=g.R) a

end St

open EmbedStd (up)
variable {x y : K} {a b : ℝ}

/-- Finite with specified standard part. -/
@[trop_unfold] def HasSt (x : K) (a : ℝ) : Prop := x =ₐ[2] up a

lemma HasSt.bdd (h : HasSt x a) : x ≼ 1 := by trop

lemma bdd_by_real (h : x ≼ 1) : ∃ a, |x| ≤ up a := by
  obtain ⟨n,h⟩ := h
  exact ⟨2^n, by rw [EmbedStd.pow, EmbedStd.ofNat]; simpa using h⟩

lemma tiny_of_le_real (h : ∀ a : ℝ, 0 < a → |x| ≤ up a) : x ≺ 1 := by
  rintro ⟨n,hn⟩
  have t := h (1/2 / 2^n) (by positivity)
  rw [EmbedStd.div, EmbedStd.div, EmbedStd.one, EmbedStd.pow, EmbedStd.ofNat] at t
  have z := (le_div_iff₀' (by positivity : (0:K)<2^n)).mp t
  have r : (1:K) ≤ 2^n * |x| := by simpa using hn
  exact (by norm_num : ¬(1:K) ≤ 1/2) (r.trans z)

def sts (x : K) : ℝ := sSup {a | up a ≤ x}

lemma has_sts (h : x ≼ 1) : HasSt x (sts x) := by
  let S : Set ℝ := {a | up a ≤ x}
  obtain ⟨a,ha⟩ := bdd_by_real h
  have se : S.Nonempty := by
    refine ⟨-a, ?_⟩
    change up (-a) ≤ _
    rw [EmbedStd.neg]
    exact (abs_le.mp ha).1
  have sb : BddAbove S := ⟨a, fun b hb => (EmbedStd.le ..).mp
    (le_trans (by exact hb) (abs_le.mp ha).2)⟩
  apply tiny_of_le_real
  intro e he
  have bot : up (sts x - e) ≤ x := by
    obtain ⟨b,bm,bw⟩ := exists_lt_of_lt_csSup se (sub_lt_self (sts x) he)

    exact ((EmbedStd.le ..).mpr bw.le).trans bm
  have top : x ≤ up (sts x + e) := by
    by_contra! q
    exact (lt_add_of_pos_right (sts x) he).not_ge (le_csSup sb q.le)
  rw [EmbedStd.add] at top
  rw [EmbedStd.sub] at bot
  trop only [top,bot]

namespace HasSt

lemma eq (h : HasSt x a) (k : HasSt y b) : a = b ↔ x =ₐ[2] y := by
  rw [← EmbedStd.eq (K:=K), ← EmbedStd.gap]
  trop

lemma le (h : HasSt x a) (k : HasSt y b) : a ≤ b ↔ x ≤ₐ[2] y := by
  rw [← EmbedStd.le (K:=K)]
  trop [EmbedStd.gap (K:=K) a b]

lemma lt (h : HasSt x a) (k : HasSt y b) : a < b ↔ ¬ y ≤ₐ[2] x := by
  rw [← k.le h, not_le]

lemma unique (h : HasSt x a) (k : HasSt x b) : a = b := (h.eq k).mpr (.refl _)
lemma sts_eq (h : HasSt x a) : sts x = a := (has_sts h.bdd).unique h

lemma of_up (a : ℝ) : HasSt (up a : K) a := AlmostEq.refl _
lemma ofReal (g : Scale) (a : ℝ) : HasSt (g.ofReal a) a := of_up (K:=g.R) _
lemma of_std (a : ℝ) : HasSt (std a) a := of_up (K:=ℝˢ) _
lemma of_approx (h : HasSt x a) (k : y =ₐ[2] x) : HasSt y a := k.trans h

lemma zero : HasSt (0 : K) (0) := by
  rw [HasSt, EmbedStd.zero]
  trop
lemma one : HasSt (1 : K) (1) := by
  rw [HasSt, EmbedStd.one]
  trop
lemma ofNat (n : ℕ) [n.AtLeastTwo] : HasSt (ofNat(n) : K) (ofNat(n)) := by
  rw [HasSt, EmbedStd.ofNat]
  trop
lemma natCast (n : ℕ) : HasSt (↑n : K) (↑n) := by
  rw [HasSt, EmbedStd.natCast]
  trop
lemma intCast (n : ℤ) : HasSt (↑n : K) (↑n) := by
  rw [HasSt, EmbedStd.intCast]
  trop
lemma ratCast (n : ℚ) : HasSt (↑n : K) (↑n) := by
  rw [HasSt, EmbedStd.ratCast]
  trop
lemma neg (h : HasSt x a) : HasSt (-x) (-a) := by
  rw [HasSt, EmbedStd.neg]
  trop
lemma abs (h : HasSt x a) : HasSt (|x|) (|a|) := by
  rw [HasSt, EmbedStd.abs]
  trop
lemma add (h : HasSt x a) (k : HasSt y b) : HasSt (x+y) (a+b) := by
  rw [HasSt, EmbedStd.add]
  trop
lemma mul (h : HasSt x a) (k : HasSt y b) : HasSt (x*y) (a*b) := by
  rw [HasSt, EmbedStd.mul]
  exact AlmostEq.mul h k h.bdd k.bdd
lemma sub (h : HasSt x a) (k : HasSt y b) : HasSt (x-y) (a-b) := by
  rw [HasSt, EmbedStd.sub]
  trop
lemma pow (h : HasSt x a) (n : ℕ) : HasSt (x^n) (a^n) := by
  rw [HasSt, EmbedStd.pow]
  exact AlmostEq.pow h h.bdd n
lemma min (h : HasSt x a) (k : HasSt y b) : HasSt (min x y) (min a b) := by
  rw [HasSt, EmbedStd.min]
  trop
lemma max (h : HasSt x a) (k : HasSt y b) : HasSt (max x y) (max a b) := by
  rw [HasSt, EmbedStd.max]
  trop

lemma inv (h : HasSt x a) (ha : a ≠ 0) : HasSt x⁻¹ a⁻¹ := by
  have k := (h.eq zero).not.mp ha
  rw [HasSt, EmbedStd.inv]
  have hx : x ≠ 0 := by trop
  have hy : (up a : K) ≠ 0 := by trop
  rw [AlmostEq, inv_sub_inv hx hy]
  trop

lemma div (h : HasSt x a) (k : HasSt y b) (hb : b ≠ 0) : HasSt (x/y) (a/b) := by
  simp_rw [div_eq_mul_inv]
  exact h.mul (k.inv hb)

lemma val {g : Scale} {z : g.R} : HasSt z.val a ↔ HasSt z a := Iff.rfl

end HasSt

theorem sts_val {g : Scale} (z : g.R) : sts z.val = sts z := rfl

end OAI.NumberTheory.RankCircuits.NSA
