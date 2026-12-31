module

public import OAI.NumberTheory.Langlands.UnitBall
public import OAI.ArithmeticGeometry.Langlands.Depth
public import OAI.NumberTheory.Langlands.Cp.SenBasic
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Fixed precision balls

Local models for windows on finite alphabets. At positive integer depth n
we use the quotient of the valuation ring of Cp by p^n. At depth zero we
use the residue field (quotient by positive valuation). The ring model
is kept opaque to simplify elaboration.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open ArithmeticGeometry.Langlands

variable (p : ℕ) [Fact p.Prime]

public abbrev Whole := ↥(unitBall (Cp p))

public structure PackedBall (n : ℕ) where
  carrier : Type
  [ring : CommRing carrier]
  proj : Whole p →+* carrier
  surj : Function.Surjective proj
  zero_pos (h : 0 < n) (x) : proj x = 0 ↔ Deep p x n
  zero_zero (h : n = 0) (x) : proj x = 0 ↔ ‖x‖ < 1

private def ballIdeal (n : ℕ) : Ideal (Whole p) where
  carrier := {x | ‖x‖ < 1 ∧ Deep p x n}
  zero_mem' := ⟨by rw [norm_zero]; exact zero_lt_one, deep_zero⟩
  add_mem' {x y} hx hy :=
    ⟨(IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx.1 hy.1), hx.2.add hy.2⟩
  smul_mem' x _ hy :=
    ⟨(norm_mul_le _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) x.prop).trans_lt hy.1),
      (deep_zero_iff.mpr x.prop).mul_of_zero_left hy.2⟩

public opaque packedBall (n : ℕ) : PackedBall p n := {
  carrier := Whole p ⧸ ballIdeal p n
  proj := Ideal.Quotient.mk _
  surj := Ideal.Quotient.mk_surjective
  zero_pos := by
    intro hn x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change ‖x‖ < 1 ∧ Deep p x n ↔ _
    refine and_iff_right_of_imp ?_
    intro hx
    rw [← pRad_zero p]
    exact hx.trans_lt ((pRad_strictAnti p) (by exact_mod_cast hn))
  zero_zero := by
    intro hn x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change ‖x‖ < 1 ∧ Deep p x n ↔ _
    rw [hn, Nat.cast_zero, deep_zero_iff]
    exact and_iff_left_of_imp le_of_lt
}

@[expose] public section

/-- Precision ball. Depth zero means residue. -/
def Ball (n : ℕ) := (packedBall p n).carrier

namespace Ball

variable (n : ℕ)

instance : CommRing (Ball p n) := (packedBall p n).ring

def proj : Whole p →+* Ball p n := (packedBall p n).proj

lemma surj : Function.Surjective (proj p n) := (packedBall p n).surj

variable {p n} {m : ℕ} {x y : Whole p}

lemma zero_iff (hn : 0 < n) : proj p n x = 0 ↔ Deep p x n :=
  (packedBall p n).zero_pos hn x

lemma eq_iff (hn : 0 < n) : proj p n x = proj p n y ↔ Deep p (x-y) n := by
  rw [← sub_eq_zero, ← map_sub, zero_iff hn]

lemma zero_iff_zero : proj p 0 x = 0 ↔ ‖x‖ < 1 :=
  (packedBall p 0).zero_zero rfl x

lemma eq_iff_zero : proj p 0 x = proj p 0 y ↔ ‖x-y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, zero_iff_zero]

lemma norm_lt (h : proj p n x = 0) : ‖x‖ < 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact zero_iff_zero.mp h
  rw [← pRad_zero p]
  exact ((zero_iff hn).mp h).trans_lt (pRad_strictAnti p (by exact_mod_cast hn))

lemma deep (h : proj p n x = 0) : Deep p x n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, deep_zero_iff]; exact x.prop
  exact (zero_iff hn).mp h

instance : Nontrivial (Ball p n) := by
  refine ⟨1,0,fun h => ?_⟩
  rw [← map_one (proj p n)] at h
  simpa using norm_lt h

instance (priority := low) : Field (Ball p 0) := IsField.toField {
  exists_pair_ne := exists_pair_ne _
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro a ha
    obtain ⟨x,rfl⟩ := surj p 0 a
    have hx : ‖(x : Cp p)‖ = 1 :=
      le_antisymm x.prop (not_lt.mp (mt zero_iff_zero.mpr ha))
    refine ⟨proj p 0 ⟨(x : Cp p)⁻¹, by simp [hx]⟩, ?_⟩
    rw [← map_mul, ← map_one (proj p 0)]
    exact congrArg _ (Subtype.ext
      (mul_inv_cancel₀ (norm_pos_iff.mp (hx.symm ▸ zero_lt_one))))
}

lemma depth_prime : Depth p (p : Whole p) 1 := by
  change ‖((p : Whole p) : Cp p)‖ = _
  push_cast
  rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap', Padic.norm_p]
  simp [pRad,Real.rpow_neg]

lemma mod_zero (hn : 0 < n) : (p : Ball p n)^n = 0 := by
  rw [← map_natCast (proj p n), ← map_pow, zero_iff hn]
  simpa using ((depth_prime (p := p)).pow n).deep

instance : CharP (Ball p 1) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by simpa using mod_zero (p := p) Nat.zero_lt_one)

variable (p)

def reduce (h : m ≤ n) : Ball p n →+* Ball p m :=
  (proj p n).liftOfSurjective (surj p n) ⟨proj p m, by
    intro x hx
    rw [RingHom.mem_ker] at *
    rcases m.eq_zero_or_pos with rfl | hm
    · exact zero_iff_zero.mpr (norm_lt hx)
    exact (zero_iff hm).mpr ((deep hx).mono (by exact_mod_cast h))⟩

@[simp]
lemma reduce_proj (h : m ≤ n) (x : Whole p) :
    reduce p h (proj p n x) = proj p m x := by
  rw [reduce, RingHom.liftOfSurjective_comp_apply]

@[simp]
lemma reduce_self (x : Ball p n) : reduce p le_rfl x = x := by
  obtain ⟨_,rfl⟩ := surj p n x; rw [reduce_proj]

@[simp]
lemma reduce_reduce {l} (h : l ≤ m) (h' : m ≤ n) (x : Ball p n) :
    reduce p h (reduce p h' x) = reduce p (h.trans h') x := by
  obtain ⟨_,rfl⟩ := surj p n x; simp

lemma reduce_surj (h : m ≤ n) : Function.Surjective (reduce p h) := by
  intro x
  obtain ⟨y,rfl⟩ := surj p m x
  exact ⟨_,reduce_proj p h y⟩

instance : CharP (Ball p 0) p := by
  rw [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast (reduce p (Nat.zero_le 1)),
    CharP.cast_eq_zero, map_zero]

end Ball
end
end OAI.NumberTheory.Langlands.WeightMonodromy.MT
end

/-!
# Finite samples at finite precision

A sample is a finite subring of a precision ball. It coerces to a type,
with a commutative ring structure, and an injective map `embed` into the
ball. Thus `A : Sample p n`, `x : A`, `A.embed x : Ball p n`.
There is a membership notation: `b ∈ A` for `b : Ball p n`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

structure Sample (p : ℕ) [Fact p.Prime] (n : ℕ) where
  subring : Subring (Ball p n)
  small : Finite subring

namespace Sample

variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

def Carrier (A : Sample p n) : Type := A.subring

instance : CoeSort (Sample p n) Type := ⟨Carrier⟩

instance (A : Sample p n) : CommRing A := inferInstanceAs (CommRing A.subring)

instance (A : Sample p n) : Finite A := A.small

instance (A : Sample p n) : Nontrivial A := inferInstanceAs (Nontrivial A.subring)

instance : Membership (Ball p n) (Sample p n) := ⟨fun A x => x ∈ A.subring⟩

@[ext]
lemma ext {A B : Sample p n} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  have e : A.subring = B.subring := SetLike.ext h
  cases A; cases B; cases e; rfl

instance : PartialOrder (Sample p n) where
  le A B := ∀ ⦃x⦄, x ∈ A → x ∈ B
  le_refl _ _ h := h
  le_trans _ _ _ f g _ h := g (f h)
  le_antisymm _ _ f g := ext fun _ => ⟨fun h => f h, fun h => g h⟩

variable (A : Sample p n)

def embed : A →+* Ball p n := A.subring.subtype

lemma injective : Function.Injective A.embed := Subtype.val_injective

lemma mem (x : A) : A.embed x ∈ A := x.2

lemma mem_iff (b) : b ∈ A ↔ ∃ x, A.embed x = b :=
  ⟨fun h => ⟨⟨b,h⟩, rfl⟩, fun ⟨x,e⟩ => e ▸ A.mem x⟩

lemma finite : Set.Finite {b | b ∈ A} := Set.finite_coe_iff.mp A.small

def codRestrict {R : Type*} [NonAssocSemiring R] (f : R →+* Ball p n) (h : ∀ x, f x ∈ A) :
    R →+* A := f.codRestrict A.subring h

@[simp]
lemma embed_codRestrict {R : Type*} [NonAssocSemiring R] (f : R →+* Ball p n) (h : ∀ x, f x ∈ A)
    (x : R) : A.embed (A.codRestrict f h x) = f x := rfl

def lift (x : A) : Whole p := (Ball.surj p n (A.embed x)).choose

@[simp]
lemma proj_lift (x : A) : Ball.proj p n (A.lift x) = A.embed x :=
  (Ball.surj p n (A.embed x)).choose_spec

def ofMap {R : Type} [Finite R] [Ring R] (f : R →+* Ball p n) : Sample p n where
  subring := f.range
  small := Set.finite_coe_iff.mpr (Set.finite_range f)

lemma mem_ofMap {R : Type} [Finite R] [Ring R] (f : R →+* Ball p n) (b) :
    b ∈ ofMap f ↔ ∃ x, f x = b := Iff.rfl

def down (h : m ≤ n) : Sample p m :=
  ofMap ((Ball.reduce p h).comp A.embed)

def reduce (h : m ≤ n) : A →+* A.down h :=
  (A.down h).codRestrict ((Ball.reduce p h).comp A.embed) fun x => ⟨x,rfl⟩

@[simp]
lemma embed_reduce (h : m ≤ n) (x : A) :
    (A.down h).embed (A.reduce h x) = Ball.reduce p h (A.embed x) := rfl

lemma reduce_surj (h : m ≤ n) : Function.Surjective (A.reduce h) := by
  intro b
  obtain ⟨x,hx⟩ := (A.down h).mem b
  exact ⟨x,(A.down h).injective hx⟩

abbrev residue : Sample p 0 := A.down (Nat.zero_le n)

def width : ℝ := Real.log (Nat.card A.residue)

variable {A}

def incl {B : Sample p n} (h : A ≤ B) : A →+* B :=
  B.codRestrict A.embed fun x => h (A.mem x)

@[simp]
lemma embed_incl {B : Sample p n} (h : A ≤ B) (x : A) :
    B.embed (incl h x) = A.embed x := rfl


lemma incl_injective {B : Sample p n} (h : A ≤ B) : Function.Injective (incl h) :=
  fun _ _ he => A.injective (congrArg B.embed he)

instance (A : Sample p 0) : CharP A p := by
  rw [CharP.charP_iff_prime_eq_zero Fact.out]
  apply A.injective
  rw [map_natCast, map_zero, CharP.cast_eq_zero]

instance (A : Sample p 1) : CharP A p := by
  rw [CharP.charP_iff_prime_eq_zero Fact.out]
  apply A.injective
  rw [map_natCast, map_zero, CharP.cast_eq_zero]

instance (priority := low) (A : Sample p 0) : Field A :=
  IsField.toField (by
    have : IsDomain A := inferInstanceAs (IsDomain A.subring)
    exact Finite.isField_of_domain A)

variable (A)

lemma log_le_width : Real.log p ≤ A.width := by
  have h := Nat.card_le_card_of_injective (ZMod.castHom (dvd_refl p) A.residue)
    (by apply ZMod.castHom_injective)
  rw [Nat.card_zmod] at h
  exact Real.log_le_log (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)) (Nat.cast_le.mpr h)

lemma width_pos : 0 < A.width :=
  lt_of_lt_of_le (Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out))) A.log_le_width

lemma width_le : A.width ≤ Real.log (Nat.card A) := Real.log_le_log
  (Nat.cast_pos.mpr Nat.card_pos)
  (Nat.cast_le.mpr (Nat.card_le_card_of_surjective _ (A.reduce_surj (Nat.zero_le n))))

lemma mem_down (h : m ≤ n) (b) : b ∈ A.down h ↔ ∃ x, Ball.reduce p h (A.embed x) = b :=
  Iff.rfl

@[simp]
lemma down_self : A.down le_rfl = A := by
  ext b
  rw [mem_down,mem_iff]; simp

@[simp]
lemma down_down {l} (h : m ≤ n) (h' : l ≤ m) :
    (A.down h).down h' = A.down (h'.trans h) := by
  ext b
  rw [mem_down, mem_down, (A.reduce_surj h).exists]
  simp

@[simp]
lemma width_down (h : m ≤ n) : (A.down h).width = A.width := by
  simp [width,residue]

lemma width_zero (A : Sample p 0) : A.width = Real.log (Nat.card A) := by
  simp [width,residue]

lemma down_mono (h : m ≤ n) : Monotone fun A : Sample p n => A.down h := by
  intro A B e b
  rw [mem_down, mem_down]
  rintro ⟨x,rfl⟩
  exact ⟨incl e x,rfl⟩

lemma width_mono : Monotone (fun A : Sample p n => A.width) := by
  intro A B e
  exact Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _
      (incl_injective (down_mono (Nat.zero_le n) e))))

end Sample
end OAI.NumberTheory.Langlands.WeightMonodromy.MT
