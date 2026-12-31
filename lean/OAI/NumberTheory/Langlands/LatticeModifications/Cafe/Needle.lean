module

public import OAI.NumberTheory.Langlands.Fr.FramedBasic
public import OAI.NumberTheory.Langlands.Fr.Trace
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Stitching two frames

Elementary approximation over two primes for auxiliary flags. We
match integral bases up to diagonal ambiguity, enough for testing
the single modification (auxiliary slot). This makes interpolation
elementary: to approach a prescribed basis closely at one prime but
be near the identity frame residually at the other, just diagonalize
at the second prime (mod its maximal ideal) by row/column operations
negligible at the first.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cafe
open Fr Matrix

set_option autoImplicit false
variable {ι : Type} [Fintype ι] [DecidableEq ι] {g : GL ι ℤ}

abbrev over (R : Type) [CommRing R] : GL ι ℤ →* GL ι R :=
  GeneralLinearGroup.map (Int.castRingHom R)

def Slim (n : ℕ) (g : GL ι ℤ) :=
  ∃ d, (over (ZMod n) g).val = diagonal d

variable {n : ℕ}

lemma Slim.inv (h : Slim n g) : Slim n g⁻¹ := by
  unfold Slim
  rw [map_inv]
  obtain ⟨d,hd⟩ := h
  set X := over (ZMod n) g
  refine ⟨(X⁻¹).val.diag, ?_⟩
  have e : diagonal d * (X⁻¹).val = 1 := hd ▸ X.val_inv
  ext i j
  by_cases he : i = j
  · simp [he]
  rw [diagonal_apply_ne _ he]
  have z := congrArg (fun M => M i j) e
  have u := congrArg (fun M => M i i) e
  rw [diagonal_mul,one_apply_ne he] at z
  rw [diagonal_mul,one_apply_eq] at u
  rw [← one_mul ((X⁻¹).val i j),← u,mul_comm (d i),mul_assoc,z,mul_zero]

lemma Slim.dvd (h : Slim n g) {i j} (e : i ≠ j) : (n : ℤ) ∣ g.val i j := by
  obtain ⟨d,hd⟩ := h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change (over (ZMod n) g).val i j = 0
  rw [hd,diagonal_apply_ne _ e]

variable {q : ℕ}

private lemma lift_scalar (h : n.Coprime q) (x : ZMod q) :
    ∃ z : ℤ, (z : ZMod n) = 0 ∧ (z : ZMod q) = x := by
  let u := ZMod.unitOfCoprime n h
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective ((↑u⁻¹ : ZMod q) * x)
  exact ⟨(n : ℤ) * z,by simp,by rw [Int.cast_mul, hz, Int.cast_natCast]; exact u.mul_inv_cancel_left _⟩

private lemma lift_one (h : n.Coprime q)
    (t : TransvectionStruct ι (ZMod q)) :
    ∃ g : GL ι ℤ, over (ZMod n) g = 1 ∧ (over (ZMod q) g).val = t.toMatrix := by
  obtain ⟨z,hz,e⟩ := lift_scalar h t.c
  have u : IsUnit (transvection t.i t.j z) :=
    (isUnit_iff_isUnit_det _).mpr (by rw [det_transvection_of_ne _ _ t.hij]; exact isUnit_one)
  refine ⟨u.unit, Units.ext ?_,?_⟩
  · ext i j
    change ((transvection t.i t.j z i j : ℤ) : ZMod n) = (1 : Matrix ι ι (ZMod n)) i j
    simp [transvection,one_apply,single_apply,hz]
  · ext i j
    change ((transvection t.i t.j z i j : ℤ) : ZMod q) = transvection _ _ t.c i j
    simp [transvection,one_apply,single_apply,e]

private lemma lift_list (h : n.Coprime q)
    (ts : List (TransvectionStruct ι (ZMod q))) :
    ∃ g : GL ι ℤ, over (ZMod n) g = 1 ∧
      (over (ZMod q) g).val = (ts.map TransvectionStruct.toMatrix).prod := by
  induction ts with
  | nil => exact ⟨1,map_one _,by simp⟩
  | cons t ts ih =>
    obtain ⟨g,x,y⟩ := lift_one h t
    obtain ⟨a,u,v⟩ := ih
    exact ⟨g*a, by rw [map_mul,x,u,one_mul], by simp [y,v]⟩

theorem stitch [Fact q.Prime] (h : n.Coprime q) (g : GL ι ℤ) :
    ∃ a, Slim n (g⁻¹ * a) ∧ Slim q a := by
  obtain ⟨l,r,d,e⟩ := Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal
    (over (ZMod q) g).val
  obtain ⟨a,x,y⟩ := lift_list h l
  obtain ⟨b,u,v⟩ := lift_list h r
  refine ⟨a*g*b,⟨1,?_⟩,d,?_⟩
  · simp [x,u]
  · simpa [y,v]

variable {p : ℕ} [Fact p.Prime] {a : GL ι ℤ} {t : ℝ}
local notation "R" => FrameC p

structure Gap (t : ℝ) (n : ℕ) (D : Fr p ι) : Prop where
  entries : ∃ d : ι → (FrameC p)ˣ,
    D.val = diagonal (fun i => (d i).val) ∧
    ∀ i j, IsInt t ((n : R) * (((d i)⁻¹).val * (d j).val))

private lemma inverse {D : Fr p ι} {d : ι → (FrameC p)ˣ}
    (e : D.val = diagonal (fun i => (d i).val)) :
    (D⁻¹).val = diagonal (fun i => ((d i)⁻¹).val) :=
  left_inv_eq_right_inv D.inv_val (by rw [e,diagonal_mul_diagonal]; simp)

private lemma cast (z : ℤ) : IsInt t (z : R) := by
  simpa using (isInt_algebraMap (d := t) (z : AinfC p))

lemma Gap.sub {D : Fr p ι} (gap : Gap t n D)
    (s : Slim n (g⁻¹ * a)) :
    SubAt t (over R a * D) (over R g * D) := by
  unfold SubAt
  rw [_root_.mul_inv_rev, mul_assoc, ← mul_assoc (over R g)⁻¹, ← map_inv, ← map_mul]
  obtain ⟨d,e,h⟩ := gap.entries
  rw [Units.val_mul, Units.val_mul, inverse e, e]
  intro i j
  rw [diagonal_mul,mul_diagonal, mul_left_comm]
  change IsInt t ((((g⁻¹ * a).val i j : ℤ) : R) * _)
  by_cases he : i = j
  · subst j
    rw [← Units.val_mul,inv_mul_cancel,Units.val_one,mul_one]
    exact cast _
  obtain ⟨z,hz⟩ := s.dvd he
  rw [hz, Int.cast_mul,Int.cast_natCast,mul_comm (n : R),mul_assoc]
  exact (cast z).mul (h i j)

lemma Gap.mate {D : Fr p ι} (gap : Gap t n D)
    (s : Slim n (g⁻¹ * a)) :
    Mate t (over R g * D) (over R a * D) :=
  ⟨gap.sub (by simpa using s.inv),gap.sub s⟩

open Filter

lemma gap_eventually (t : ℝ) {D : Fr p ι} {d : ι → (FrameC p)ˣ}
    (e : D.val = diagonal (fun i => (d i).val)) :
    ∀ᶠ k : ℕ in atTop, Gap t (p^k) D := by
  have h : ∀ᶠ k : ℕ in atTop, ∀ i j, IsInt t (((p^k : ℕ) : R) * (((d i)⁻¹).val * (d j).val)) := by
    simpa only [Nat.cast_pow,eventually_all] using fun _ _ => eventually_isInt _ t
  exact h.mono fun _ x => ⟨d,e,x⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cafe
