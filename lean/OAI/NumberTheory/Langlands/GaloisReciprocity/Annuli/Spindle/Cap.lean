module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle.Cord
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle.Coin
import OAI.NumberTheory.Langlands.Witt.Laurent.DigitTerm
import OAI.NumberTheory.Langlands.ValuationFraction

/-!
# Integral caps of raw series
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands FF Witt Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle

open Pricing
variable {p : ℕ} [Fact p.Prime] (n : ℕ)

/-- Coercion to raw series. -/
abbrev dropIn : A p →+* Raw p := algebraMap _ _

lemma drop_eq (x : A p) : dropIn x = Bounded.of (Laurent.of x) := rfl

lemma drop_cast (x : A p) (j : ℕ) : (dropIn x).digit j = (x.digit j).val := by
  simp [drop_eq]

lemma drop_neg (x : A p) (j : ℤ) (h : j < 0) : (dropIn x).digit j = 0 := by
  simp [drop_eq, Laurent.digit_of_neg _ h]

lemma drop_teich (x : unitBall (Fiber p)) :
    dropIn (WittVector.teichmuller p x) = Bounded.teich p x.val := by
  rw [drop_eq]
  exact Bounded.of_teich _

lemma drop_bracket (q : ℚ) (h : 0 ≤ q) :
    dropIn (boxBracket p q) = orb p 0 q := by
  simp [boxBracket_eq, drop_teich, boxTilt_val _ h, orb]

lemma drop_chip (j : ℕ) (q : ℚ) (h : 0 ≤ q) : dropIn (chip p j q) = orb p j q := by
  simp [chip, drop_bracket q h, orb, Algebra.smul_def]

lemma drop_inj : Function.Injective (dropIn (p:=p)) := Bounded.of_injective.comp Laurent.of_injective

lemma drop_mod (x y : A p) :
    (p:A p) ^ n ∣ x - y ↔ ∀ j : Fin n, (dropIn x).digit j = (dropIn y).digit j := by
  have k : (p:A p) ^ n ∣ x - y ↔ (Laurent.of x - Laurent.of y).Fil n := by
    rw [Laurent.fil_iff, Laurent.pz_natCast]
    simp only [←map_sub, ←map_natCast Laurent.of p, ←map_pow, ←map_mul,
      Laurent.of_injective.eq_iff]
    simp only [dvd_def, eq_comm]
  rw [k, Laurent.fil_sub_iff]
  simp only [drop_eq, Bounded.digit_of, Subtype.val_inj]
  constructor
  · exact fun h j => h _ (by omega)
  · intro h j g
    rcases lt_or_ge j 0 with l | l
    · simp [Laurent.digit_of_neg _ l]
    lift j to ℕ using l
    exact h ⟨j, by omega⟩

def Ready (x : Raw p) := ∀ j : Fin n, ‖x.digit j‖ ≤ 1

lemma ready_drop (x : A p) : Ready n (dropIn x) := by
  intro j
  rw [drop_cast]
  exact (x.digit _).property

def take (x : Fiber p) : unitBall (Fiber p) :=
  if h : ‖x‖ ≤ 1 then ⟨x, h⟩ else 0

lemma take_val {x : Fiber p} (h : ‖x‖ ≤ 1) : (take x).val = x := by rw [take, dite_eq_left h]

def bead (x : Raw p) (j : ℕ) : A p :=
  WittVector.teichmuller p (take (x.digit j)) * p ^ j

def cap (x : Raw p) := ∑ j : Fin n, bead x j

variable {n} {x : Raw p}

lemma digit_bead (h : Ready n x) (j : Fin n) (i : ℤ) :
    (dropIn (bead x j)).digit i = if i = j then x.digit i else 0 := by
  rw [bead, map_mul, drop_teich, take_val (h j), Bounded.digit, map_mul, map_pow, map_natCast,
    map_pow, map_natCast, Bounded.toLaurent_teich, Laurent.digit_mul_pow, Laurent.digit_teich]
  simp +contextual [sub_eq_zero]

lemma digit_cap (h : Ready n x) (i : ℤ) :
    (dropIn (cap n x)).digit i = if 0 ≤ i ∧ i < n then x.digit i else 0 := by
  have k (s : Finset (Fin n)) (m : ℤ) :
      (dropIn (∑ j ∈ s, bead x j)).digit m = if ∃ j ∈ s, m = (j.val:ℤ) then x.digit m else 0 := by
    induction s using Finset.induction_on generalizing m with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, map_add, Bounded.digit, map_add, Laurent.digit_add_of_disjoint]
      · rw [Bounded.digit_toLaurent, Bounded.digit_toLaurent, digit_bead h a, ih]
        simp only [Finset.mem_insert, or_and_right, exists_or, exists_eq_left]
        split
        · subst m
          simp [ha, Fin.val_inj]
        · simp [*]
      · intro r
        rw [Bounded.digit_toLaurent, Bounded.digit_toLaurent, digit_bead h a, ih]
        split
        · subst r; simp [ha, Fin.val_inj]
        · exact Or.inl rfl
  rw [cap, k]
  congr 1
  simp
  constructor
  · rintro ⟨_, rfl⟩; omega
  · rintro ⟨e, d⟩; lift i to ℕ using e; exact ⟨⟨i, by omega⟩, rfl⟩

lemma digit_cap_fin (h : Ready n x) (i : Fin n) :
    (dropIn (cap n x)).digit i = x.digit i := by
  rw [digit_cap h, ite_eq_left (by omega)]

lemma digit_bare (h : Ready n x) (i : ℤ) :
    (x - dropIn (cap n x)).digit i = if 0 ≤ i ∧ i < n then 0 else x.digit i := by
  rw [Bounded.digit, map_sub]
  exact Laurent.digit_sub_mask (fun i => 0 ≤ i ∧ i < n) (digit_cap h) i

lemma cap_congr {y : Raw p} (h : ∀ i : Fin n, x.digit i = y.digit i) : cap n x = cap n y := by
  simp [cap, bead, h]

lemma cap_bracket (h : Ready n x) (q : ℚ) (g : 0 ≤ q) :
    cap n (orb p 0 q * x) = boxBracket p q * cap n x := by
  have k : Ready n (orb p 0 q * x) := by
    intro i
    rw [digit_orb_zero_mul, norm_mul, Tilt.norm_scale]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (h i)
    rw [←pRad_zero p, pRad_le_pRad]
    exact_mod_cast g
  apply drop_inj
  apply Bounded.ext_digit
  intro i
  rw [map_mul, drop_bracket q g, digit_cap k, digit_orb_zero_mul _ _ (dropIn _), digit_cap h]
  split
  · exact digit_orb_zero_mul ..
  · rw [mul_zero]

variable {t : Taper} {a : Aim} {v : ℝ} {c : Shade}

lemma Fine.ready (f : Fine n t a v c x) (g : 0 ≤ v) : Ready n x := by
  intro j
  rw [←pRad_zero p]
  exact (f _).trans (pRad_le_pRad.mpr (g.trans (tension_fin _ _ _ _ _ j)))

lemma Fine.bare (f : Fine n t a v c x) (g : 0 ≤ v) (b : Shade) :
    Fine n t a v b (x - dropIn (cap n x)) := by
  intro i
  rw [digit_bare (f.ready g)]
  split
  · simpa using pRad_nonneg p _
  · have h : (i:ℝ) ≤ 0 ∨ n ≤ (i:ℝ) := by exact_mod_cast (show i ≤ 0 ∨ (n:ℤ) ≤ i by omega)
    simpa only [tension, t.outer n _ h] using f i

/-- Each bead of a compliant cap is a multiple of the integral contour generator. -/
lemma Fine.bead_dvd (f : Fine n t a v c x) (g : 0 ≤ v) (i : Fin n) (q : ℚ)
    (e : (q:ℝ) = tension n t a v c i) : chip p i q ∣ bead x i := by
  have q0 : 0 ≤ q := by
    apply Rat.cast_nonneg (K:=ℝ) |>.mp
    rw [e]
    exact g.trans (tension_fin _ _ _ _ _ i)
  rw [chip, bead, mul_comm (WittVector.teichmuller _ _)]
  apply mul_dvd_mul_left
  rw [boxBracket_eq]
  apply map_dvd
  have h : ‖(take (x.digit i)).val‖ ≤ ‖(boxTilt p q).val‖ := by
    rw [take_val (f.ready g i), boxTilt_val _ q0, Tilt.norm_scale, e]
    exact f _
  exact unitBall.dvd_iff_norm_le.mpr h

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Clear all digits outside the active register, for integral input. -/
def trim (n : ℕ) (x : I → A p) := fun i => cap n (dropIn (x i))

lemma trim_congr {x y : I → A p} (h : mint n x = mint n y) : trim n x = trim n y := by
  rw [mint_eq] at h
  funext i
  exact cap_congr ((drop_mod ..).mp (h i))

@[simp] lemma mint_trim (x : I → A p) : mint n (trim n x) = mint n x := by
  rw [mint_eq]
  exact fun i => (drop_mod ..).mpr (digit_cap_fin (ready_drop _ _))

omit [Fintype I] [DecidableEq I] in
lemma trim_zero : trim n (0 : I → A p) = 0 := by
  funext i
  have h : take (0 : Fiber p) = 0 := Subtype.ext (take_val (by simp))
  simp [trim, cap, bead, h]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle
