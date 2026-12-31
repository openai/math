module

public import OAI.NumberTheory.Langlands.LatticeModifications.Escape.Bands.Heis
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Upper

/-!
# Aligning a panel, and gathering its perturbation

Use conjugation by `swivel` to sort diagonal coefficients. In rank one
the whole upper cell group now lies in three-band matrices. Such
upper factors can be pushed leftward along any other panels sorted
in the same sense.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

open Tori Gauge Escape Bands

variable {n : ℕ} {E R A : Type} [CommRing R] [CommRing A]
  (s : Step n E) (d : Bool)

def turnIndex (i : Fin n) : Fin n := if s.down = d then i else i.rev

lemma turnIndex_turnIndex (i) : s.turnIndex d (s.turnIndex d i) = i := by
  by_cases h : s.down = d <;> simp [turnIndex,h]

set_option backward.isDefEq.respectTransparency.types false in
open Classical in
lemma eta_turn (e i) :
    s.eta d e i = if e = s.factor ∧ (s.turnIndex d i).val < s.rank then
      (if s.down then 1 else -1) else 0 := by
  simp only [eta,turnIndex]
  congr! 1
  split <;> simp [eq_comm (a:=s.factor),Fin.rev]
  omega

lemma turnIndex_high (e i j)
    (h : s.High e (s.turnIndex d i)) (k : ¬s.High e (s.turnIndex d j)) :
    s.eta d e j < s.eta d e i := by
  classical
  rw [eta_turn,eta_turn]
  cases hd : s.down <;> simp only [High,hd] at h k <;>
    split_ifs <;> simp_all

def swivelMatrix : MatFamily n E R :=
  fun _ => Matrix.of fun i j => if s.turnIndex d i = j then 1 else 0

set_option backward.isDefEq.respectTransparency.types false in
lemma swivelMatrix_mul (x : MatFamily n E R) (e i j) :
    (s.swivelMatrix (R:=R) d * x) e i j = x e (s.turnIndex d i) j := by
  simp [swivelMatrix,Matrix.mul_apply,ite_mul]

set_option backward.isDefEq.respectTransparency.types false in
lemma mul_swivelMatrix (x : MatFamily n E R) (e i j) :
    (x * s.swivelMatrix (R:=R) d) e i j = x e i (s.turnIndex d j) := by
  simp [swivelMatrix,Matrix.mul_apply,mul_ite,
    (show Function.Involutive (s.turnIndex d) from s.turnIndex_turnIndex d).eq_iff]

lemma swivelMatrix_self :
    s.swivelMatrix (R:=R) d * s.swivelMatrix d = 1 := by
  ext; rw [swivelMatrix_mul]; simp [swivelMatrix, turnIndex_turnIndex,Matrix.one_apply]

def swivel : Gauge n E R :=
  ofMatrix _ _ (s.swivelMatrix_self d) (s.swivelMatrix_self d)

lemma matrix_swivel : matrix (s.swivel (R:=R) d) = s.swivelMatrix d := rfl

lemma inv_swivel : (s.swivel (R:=R) d)⁻¹ = s.swivel d := rfl

lemma swivel_self : s.swivel (R:=R) d * s.swivel d = 1 := mul_inv_cancel _

lemma map_swivel (f : A →+* R) :
    Gauge.map f (s.swivel d) = s.swivel d := by
  apply matrix_injective
  rw [matrix_map, matrix_swivel, matrix_swivel]
  ext
  simp [swivelMatrix, MatFamily.map_apply, RingHom.mapMatrix_apply, apply_ite f]

lemma swivel_diag (z : Rˣ) :
    s.swivel d * s.diag z * s.swivel d = dg (powv z (s.eta d)) := by
  classical
  apply matrix_injective
  rw [map_mul,map_mul,matrix_swivel]
  ext e i j
  rw [mul_swivelMatrix,swivelMatrix_mul,matrix_diag,matrix_apply,dg_apply,
      Matrix.diagonal_apply,Matrix.diagonal_apply]
  simp only [(Function.Involutive.injective (s.turnIndex_turnIndex d)).eq_iff]
  simp only [powv,eta_turn]
  split_ifs <;> simp_all

def pluck (x : s.UpperIdx → R) : (std n d).Strip E R :=
  Strip.read _ (s.swivelMatrix d * s.off x * s.swivelMatrix d)

lemma pluck_apply (x : s.UpperIdx → R) (p : (std n d).Root) (e) :
    s.pluck d x p e = s.off x e (s.turnIndex d p.i) (s.turnIndex d p.j) := by
  rw [pluck, Strip.read,mul_swivelMatrix,swivelMatrix_mul]

lemma small_pluck (x : s.UpperIdx → R) {I : Ideal R} (h : ∀ i, x i ∈ I) :
    (s.pluck d x).Small I := by
  intro p e
  rw [pluck_apply,off,Matrix.of_apply]
  split
  · exact h _
  · exact I.zero_mem

lemma swivel_upper (hr : s.rank = 1) (x : s.UpperIdx → R) :
    s.swivel d * s.upper x * s.swivel d = (s.pluck d x).u := by
  apply matrix_injective
  rw [map_mul,map_mul,matrix_swivel,matrix_upper,mul_add,add_mul,mul_one,
      swivelMatrix_self,Strip.matrix_u,pluck,Strip.m_read]
  intro e i j h
  rw [mul_swivelMatrix, swivelMatrix_mul, off, Matrix.of_apply]
  split
  · next k => exact (not_lt_of_ge h (eta_pos s d hr _ _ _ (s.turnIndex_high d _ _ _ k.1 k.2))).elim
  · rfl

/-- Sorted step matrix. -/
def chord (z : Rˣ) := dg (powv z (s.eta d))

lemma bend (hr : s.rank = 1) (f : A →+* R)
    (x : s.UpperIdx → A) (z : Rˣ) :
    Gauge.map f (s.swivel d * s.upper x) * s.diag z * s.swivel d =
      Gauge.map f (s.pluck d x).u * s.chord d z := by
  rw [← swivel_upper _ _ hr, chord, ← swivel_diag]
  simp only [map_mul,map_swivel,mul_assoc]
  rw [← mul_assoc _ (s.swivel d) (s.diag z * s.swivel d),swivel_self,one_mul]

/-- Push coordinates toward the beginning of the path. -/
def reel (t : A) (x : (std n d).Strip E A) : (std n d).Strip E A :=
  fun p e => t ^ (s.eta d e p.i - s.eta d e p.j).toNat * x p e

lemma small_reel (t : A) {x : (std n d).Strip E A} {I : Ideal A} (h : x.Small I) :
    (s.reel d t x).Small I :=
  fun p e => I.mul_mem_left _ (h p e)

lemma chord_mul (hr : s.rank = 1) (f : A →+* R) {z : Rˣ} {t : A} (ht : f t = z.val)
    (x : (std n d).Strip E A) :
    s.chord d z * Gauge.map f x.u =
      Gauge.map f (s.reel d t x).u * s.chord d z := by
  apply Strip.dg_mul_u_map
  intro p e
  rw [reel,map_mul,map_pow,ht,← Units.val_pow_eq_pow_val]
  simp only [powv]
  rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (eta_root s d hr p e)),zpow_sub,div_eq_mul_inv]

end OAI.NumberTheory.Langlands.LatticeModifications.Step
