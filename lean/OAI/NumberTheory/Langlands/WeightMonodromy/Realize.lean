module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ChipCore
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Radial

/-!
# Concrete characterization of the chip

The stack profile of W5 shifted to stage j (temperature unchanged,
negative log radius increased by j log p) pushes isomorphically
onto the chip profile by restriction along the canonical copy of
`ZMod (p^l)`. A scalar on that stack profile corresponds to the
chip scalar when it represents the latter in stage j.

`WChip.Theorem` states existence of such a chip.
-/

open OAI.NumberTheory.Langlands.WeightMonodromy

attribute [local instance] MT.Bank.Radial.control MT.Bank.Radial.split

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip

open ArithmeticGeometry.Langlands Langlands

open Langlands.WeightMonodromy.MT Langlands.EN Langlands.Witt
open scoped Langlands.Ac

/-! ## Projection at a stage -/

variable (p : ℕ) [Fact p.Prime]
local notation "T" => unitBall (Tilt p (Cp p))

/-- Untwisted sharp mod p. -/
public def sharp : T →+* Ball p 1 where
  toFun x := Ball.proj p 1 (Tilt.sharpInt x)
  map_zero' := by rw [map_zero, map_zero]
  map_one' := by rw [map_one, map_one]
  map_mul' _ _ := by rw [map_mul, map_mul]
  map_add' x y := by
    rw [← map_add, Ball.eq_iff Nat.zero_lt_one, Nat.cast_one, Deep, pRad, Real.rpow_neg_one]
    exact (Tilt.norm_sharp_add_sub_le x.val y.val).trans
      (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg _)) (max_le x.2 y.2))

@[expose] public section

variable (l : ℕ) (j : ℤ)

/-- Stage-j image in the stack over the entire mod-p ring. -/
def proj : AinfC p →+* Stack p l (Ball p 1) :=
  (Stack.map p l (sharp p)).comp ((Stack.of p l).comp (Witt.frob ^ (-j)).toRingHom)

/-- Lift at stage j. -/
def root (x : T) : Whole p := Tilt.sharpInt ((AG.pfrobEquiv _ p ^ (-j)) x)

theorem proj_teich (x : T) :
    proj p l j (WittVector.teichmuller p x) =
      Stack.teich p l (Ball.proj p 1 (root p j x)) := by
  change Stack.map p l _ (Stack.of p l ((Witt.frob ^ (-j)) _)) = _
  rw [Witt.frob_zpow_teichmuller, Stack.of_teichmuller, Stack.map_teich]
  rfl

theorem coeff_proj (x : AinfC p) (i : Fin l) :
    (proj p l j x).coeff i = Ball.proj p 1 (root p j (x.coeff i)) := by
  change (Stack.map p l _ (Stack.of p l ((Witt.frob ^ (-j)) _))).coeff i = _
  rw [Stack.coeff_map, Stack.coeff_of, Witt.frob_zpow, Witt.coeff_congr]
  rfl

theorem proj_frob (k : ℤ) (x : AinfC p) :
    proj p l j ((Witt.frob ^ k) x) = proj p l (j-k) x := by
  unfold proj
  rw [show -(j-k) = -j+k by omega, zpow_add]
  rfl

theorem trunc_proj {l k : ℕ} (h : k ≤ l) (x : AinfC p) :
    Stack.trunc h (proj p l j x) = proj p k j x := by
  change Stack.trunc h (Stack.map p l _ (Stack.of p l _)) = _
  rw [Stack.trunc_map, Stack.trunc_of]
  rfl

theorem root_pow (k : ℕ) (x : T) :
    root p j x ^ (p^k) = root p (j-k) x := by
  rw [root, root, ← map_pow, ← pfrobEquiv_pow_apply k,
    show -(j-k) = (k:ℤ) + -j by omega, zpow_add, zpow_natCast]
  rfl

theorem iterate_proj (k : ℕ) (x : AinfC p) :
    Stack.map p l (iterateFrobenius (Ball p 1) p k) (proj p l j x) =
      proj p l (j-k) x := by
  apply Stack.ext
  intro i
  rw [Stack.coeff_map, coeff_proj, coeff_proj, ← root_pow, map_pow]
  exact iterateFrobenius_def ..

/-- Apply an Ainf map when p^l vanishes. -/
theorem apply_eq_sum {R : Type*} [Ring R] (f : AinfC p →+* R)
    (h : (p : R)^l = 0) (x : AinfC p) :
    f x = ∑ i ∈ Finset.range l,
      f (WittVector.teichmuller p (x.digit i)) * (p : R)^i := by
  obtain ⟨b, hb⟩ := WittVector.dvd_sub_sum x l
  have := congrArg f hb
  simpa only [map_sub, map_mul, map_pow, map_sum, map_natCast, h, zero_mul,
    sub_eq_zero] using this

theorem root_zero (x : T) : root p 0 x = Tilt.sharpInt x := by simp [root]

theorem ghost_proj {l j : ℕ} (hl : 0 < l) (hj : l ≤ j) (x : AinfC p) :
    Stack.ghost hl hj (proj p l j x) = Ball.proj p l (Ainf.theta p (Cp p) x) := by
  rw [← RingHom.comp_apply, ← RingHom.comp_apply (Ball.proj p l),
      apply_eq_sum _ l _ (Ball.mod_zero hl), apply_eq_sum _ l ((Ball.proj p l).comp _) (Ball.mod_zero hl)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, proj_teich, Stack.ghost_teich,
      Ainf.theta_teichmuller, root_pow, sub_self, root_zero]

/-! ## Realization -/

abbrev Z (p l : ℕ) := ZMod (p^l)

/-- Slide profile into stage coordinates. -/
abbrev shiftTo (p : ℕ) (j : ℤ) (f : Image) := slide (j * Real.log p) f

variable {p} [Env] {B : Bank} [B.Radial] {m : Mode} {s : ℝ}

local notation "S" => B.geo.socket

def scalar (A : Sample p 1) (l : ℕ) : Z p l →+* Stack p l A :=
  ZMod.castHom (dvd_refl _) _

/-- Auxiliary stack profile. Use with WFit, height bounded. -/
def aux (O : Optic B p m) (A : Sample p 1) (l : ℕ) (h : ℝ) (f : Image) :
    Sb ((S).W.eval h ((S).cell (Stack p l A))) :=
  (S).load h (Stack p l A) (O.stack A l f)

/-- Restriction to the scalar label. -/
abbrev restrict (B : Bank) [B.Radial] (A : Sample p 1) (l : ℕ) (h : ℝ) :=
  B.geo.socket.castAt h (scalar A l).toAddMonoidHom

structure Realizes (C : WChip B.geo p m s) (O : Optic B p m) : Prop where
  push (A : Sample p 1) (l : ℕ) (j : ℤ) {h f}
      (hf : Valid p s h f) (fit : WFit m A l (shiftTo p j f)) :
    (restrict B A l h).push (aux O A l h (shiftTo p j f)) = C.val (Z p l) h f
  monic (A : Sample p 1) (l : ℕ) (j : ℤ) {h f}
      (hf : Valid p s h f) (fit : WFit m A l (shiftTo p j f)) :
    ((aux O A l h (shiftTo p j f)).incl ≫ₐ restrict B A l h).Monic
  act (A : Sample p 1) (l : ℕ) (j : ℤ) {h f}
      (hf : Valid p s h f) (fit : WFit m A l (shiftTo p j f))
      (x : AinfC p) (b : Stack p l A) (hb : Stack.map p l A.embed b = proj p l j x) :
    (aux O A l h (shiftTo p j f)).incl ≫ₐ restrict B A l h ≫ₐ C.actAt (Z p l) h x =
      (aux O A l h (shiftTo p j f)).incl ≫ₐ (S).castAt h (AddMonoidHom.mulLeft b) ≫ₐ restrict B A l h

/-- Chip theorem: every good optic gives such an action. -/
class Theorem : Prop where
  exists_realizing [Env] {B : Bank} [B.Radial] {p : ℕ} [Fact p.Prime] {m : Mode}
      (O : Optic B p m) [O.Radial] (s : ℝ) :
    ∃ C : WChip B.geo p m s, C.Realizes O

end

end OAI.NumberTheory.Langlands.WeightMonodromy.WChip

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Optic

variable [EN.Env] [WChip.Theorem] {B : Bank} [B.Radial] {p : ℕ} [Fact p.Prime] {m : Mode}
variable (O : Optic B p m) [O.Radial] (s : ℝ)

/-- Chosen action per optic and shell. -/
public def chip : WChip B.geo p m s :=
  (WChip.Theorem.exists_realizing O s).choose

public theorem realizes : (O.chip s).Realizes O :=
  (WChip.Theorem.exists_realizing O s).choose_spec

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Optic
