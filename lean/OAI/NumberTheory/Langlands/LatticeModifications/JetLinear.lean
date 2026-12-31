module

public import OAI.NumberTheory.Langlands.LatticeModifications.Affine
public import OAI.NumberTheory.Langlands.AG.Gr.Linear

import OAI.NumberTheory.Langlands.LatticeModifications.JetLift
import OAI.NumberTheory.Langlands.AG.Gr.Extension
import Mathlib.RingTheory.WittVector.Identities

/-!
# Linear approximation of finite jet groups

Pilot at level one via determinants. Each successive jet group has
a vector kernel, the last Witt digit.
-/

open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.jet
open AG Space Gr

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    {n : ℕ} {E : Type} {l : ℕ} {A B : CommAlgCat.{0} k}

private abbrev Slot (n : ℕ) (E : Type) := E × Fin n × Fin n

section Last

open JetRing _root_.WittVector
variable {R S : Type} [CommRing R] [CommRing S]

private def last (p : ℕ) [Fact p.Prime] (l : ℕ) (x : R) : JetRing p (l+1 : ℕ) R :=
  JetRing.mk p (fun i _ => if i = l then x else 0)

private lemma show_last (x : WittVector p R) (l : ℕ) :
    last p l (x.coeff 0) = JetRing.of (verschiebung^[l] x) := by
  ext i h
  simp only [last,JetRing.coeff_mk,JetRing.coeff_of]
  norm_cast at h
  split
  · subst i
    simpa using (iterate_verschiebung_coeff x l 0).symm
  · exact (iterate_verschiebung_coeff_eq_zero x (by omega)).symm

omit [CommRing R] in
private lemma coeff_surj (p : ℕ) (x : R) :
    ∃ w : WittVector p R, w.coeff 0 = x :=
  ⟨WittVector.mk p (fun _ => x),rfl⟩

variable (p l)

private lemma last_add (x y : R) : last p l (x+y) = last p l x + last p l y := by
  obtain ⟨w,rfl⟩ := coeff_surj p x
  obtain ⟨z,rfl⟩ := coeff_surj p y
  rw [← WittVector.add_coeff_zero,show_last,show_last,show_last,iterate_map_add,map_add]

private lemma last_sq [ZeroCast R p] (hl : 0 < l) (x y : R) :
    last p l x * last p l y = 0 := by
  cases subsingleton_or_nontrivial R
  · ext; exact Subsingleton.elim ..
  have := ZeroCast.charP R p
  obtain ⟨w,rfl⟩ := coeff_surj p x
  obtain ⟨z,rfl⟩ := coeff_surj p y
  rw [show_last,show_last,← map_mul,iterate_verschiebung_mul]
  ext i h
  rw [JetRing.coeff_of,JetRing.coeff_zero]
  norm_cast at h
  exact iterate_verschiebung_coeff_eq_zero _ (by omega)


private lemma up : (l : ℕ∞) ≤ (l+1 : ℕ) := by exact_mod_cast Nat.le_succ l

private lemma step : (l : ℕ∞) < (l+1 : ℕ) := by exact_mod_cast Nat.lt_succ_self l

private lemma last_coeff (x : R) : (last p l x).coeff l (step l) = x := by simp [last]

private lemma last_map (φ : R →+* S) (x : R) :
    JetRing.map φ (last p l x) = last p l (φ x) := by
  ext i
  by_cases h : i = l <;> simp [last,h]

private lemma last_lower (x : R) : JetRing.lower (up l) (last p l x) = 0 := by
  ext i h
  norm_cast at h
  simp [last,h.ne]

private lemma last_of (x : JetRing p (l+1 : ℕ) R) (e : JetRing.lower (up l) x = 0) :
    last p l (x.coeff l (step l)) = x := by
  ext i h
  by_cases m : i = l
  · subst i; exact last_coeff ..
  have u : (i : ℕ∞) < l := by norm_cast at *; omega
  simp only [last,JetRing.coeff_mk,ite_eq_right m]
  simpa using congrArg (fun z => z.coeff i u) e.symm

end Last


section Kernel

open Matrix
variable (p l)

private abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

private def mark (x : Slot n E → A) (e : E) : Mat n (JetRing p (l+1 : ℕ) A) :=
  Matrix.of fun i j => last p l (x (e,i,j))

private lemma mark_add (x y : Slot n E → A) (e : E) :
    mark p l (x+y) e = mark p l x e + mark p l y e :=
  Matrix.ext fun _ _ => last_add ..

variable [ZeroCast k p] {l} (hl : 0 < l)

include hl in
private lemma mark_sq (x y : Slot n E → A) (e : E) :
    mark p l x e * mark p l y e = 0 :=
  Matrix.ext fun _ _ => by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun _ _ => last_sq p l hl _ _

private def bead (hl : 0 < l) (x : Slot n E → A) : jet p k n E (l+1 : ℕ) A :=
  fun e => ⟨1 + mark p l x e, 1 - mark p l x e,
    by rw [add_mul,one_mul,mul_sub,mul_one,mark_sq p hl,sub_zero,sub_add_cancel],
    by rw [mul_add,mul_one,sub_mul,one_mul,mark_sq p hl,sub_zero,sub_add_cancel]⟩


variable (k n E)

private def steps (hl : 0 < l) :
    VectorKernel (lower (up l) : jet p k n E _ ⟶ _) (Slot n E) where
  isHom := lower_isHom _
  sectionMap := lift (by exact_mod_cast hl) _
  split x := congrArg (fun z => z.app x) (lift_lower ..)
  vec := bead p hl
  map_vec φ x := funext fun e => Units.ext (by
    change (JetRing.map φ.hom.toRingHom).mapMatrix (1 + _) = 1 + _
    rw [map_add,map_one]
    exact congrArg _ (Matrix.ext fun _ _ => last_map ..))
  vec_add x y := funext fun e => Units.ext (by
    change 1 + mark p l (x+y) e = (1 + mark p l x e) * (1 + mark p l y e)
    rw [mul_add,mul_one,add_mul,one_mul,mark_sq p hl,add_zero,mark_add,add_assoc])
  inj A x y h := by
    funext ⟨e,i,j⟩
    have q : mark p l x e = mark p l y e :=
      add_left_cancel (congrArg (fun z => (z e).val) h)
    rw [← last_coeff p l (x _),← last_coeff p l (y _)]
    exact congrArg (fun z => (z i j).coeff l (step l)) q
  q_vec x := funext fun e => Units.ext (by
    change (JetRing.lower (up l)).mapMatrix (1 + _) = 1
    rw [map_add,map_one,add_eq_left]
    exact Matrix.ext fun _ _ => last_lower ..)

  surj {A} g e := by
    let M (t : E) := (g t).val - 1
    have clear (t) : (JetRing.lower (up l)).mapMatrix (M t) = 0 := by
      unfold M; rw [map_sub,map_one,sub_eq_zero]
      exact congrArg (fun z => (z t).val) e
    let x : Slot n E → A := fun (t,i,j) => (M t i j).coeff l (step l)
    have key (t) : mark p l x t = M t :=
      Matrix.ext fun i j => last_of p l _ (congrArg (fun z => z i j) (clear t))
    exact ⟨x,funext fun t => Units.ext (show 1 + mark p l x t = _ by
      rw [key]; unfold M; rw [add_sub_cancel])⟩

end Kernel

section Start

private def res (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] :
    JetRing p (1 : ℕ) R ≃+* R :=
  RingEquiv.ofBijective (JetRing.residue (by simp)) (by
    constructor
    · intro x y h
      rw [JetRing.residue_eq,JetRing.residue_eq] at h
      ext i hi
      obtain rfl : i = 0 := by simpa using hi
      exact h
    · intro x
      exact ⟨JetRing.mk p (fun _ _ => x), by rw [JetRing.residue_eq,JetRing.coeff_mk]⟩)

private def mat (x : Slot n E → A) (e : E) : Mat n A :=
  Matrix.of fun i j => x (e,i,j)

private def a (g : jet p k n E (1 : ℕ) A) (e : E) : Mat n A :=
  (res p A).toRingHom.mapMatrix (g e).val

private lemma a_mul (g h : jet p k n E (1 : ℕ) A) (e : E) :
    a (g*h) e = a g e * a h e := map_mul _ _ _

private lemma a_map (φ : A ⟶ B) (g : jet p k n E (1 : ℕ) A) (e : E) :
    a ((jet ..).map φ g) e = φ.hom.toRingHom.mapMatrix (a g e) :=
  Matrix.ext fun _ _ => JetRing.residue_map (by simp) ..

private lemma via_mat {x y : Slot n E → A} (h : ∀ e, mat x e = mat y e) : x = y :=
  funext fun (e,i,j) => congrArg (fun z => z i j) (h e)

private def run (g : jet p k n E (1 : ℕ) A) : (Slot n E → A) →ₗ[A] (Slot n E → A) where
  toFun x := fun (e,i,j) => (a g e * mat x e) i j
  map_add' x y := via_mat fun e => mul_add (a g e) (mat x e) (mat y e)
  map_smul' r x := via_mat fun e => mul_smul_comm r (a g e) (mat x e)

private lemma mat_run (g : jet p k n E (1 : ℕ) A) (x : Slot n E → A) (e : E) :
    mat (run g x) e = a g e * mat x e := rfl

variable (p k n E) in
private def walk : Rep (jet p k n E (1 : ℕ)) (Slot n E) where
  act := run
  one x := via_mat fun e => by
    rw [mat_run]
    rw [show a 1 e = _ from map_one _,one_mul]
  mul g h x := via_mat fun e => by rw [mat_run,mat_run,mat_run,a_mul,mul_assoc]
  map φ g x := via_mat fun e => by
    rw [mat_run,a_map]
    exact (map_mul φ.hom.toRingHom.mapMatrix _ _).symm

private lemma via_a {g h : jet p k n E (1 : ℕ) A} (w : ∀ e, a g e = a h e) : g = h :=
  funext fun e => Units.ext ((res p A).mapMatrix.injective (w e))

variable [Fintype E]

private def d (x : Slot n E → A) : A := ∏ e, (mat x e).det

variable (p) in
private def bike (x : Slot n E → A) (h : IsUnit (d x)) : jet p k n E (1 : ℕ) A :=
  fun e => ((Matrix.isUnit_iff_isUnit_det _ |>.mpr
    (IsUnit.prod_iff.mp h e (Finset.mem_univ _))).map (res p A).mapMatrix.symm).unit

private lemma bike_a (x : Slot n E → A) (h : IsUnit (d x)) (e : E) :
    a (bike p x h) e = mat x e :=
  (res p A).mapMatrix.apply_symm_apply (mat x e)

private lemma d_smul (r : A) (x : Slot n E → A) :
    d (r • x) = r ^ (n * Fintype.card E) * d x := by
  have w (e) : (mat (r • x) e).det = r ^ n * (mat x e).det := by
    change (r • mat x e).det = _
    simpa only [Fintype.card_fin] using Matrix.det_smul (mat x e) r
  simp [d,w,Finset.prod_mul_distrib,pow_mul]

variable (p k n E) in
private def tour : Pilot (jet p k n E (1 : ℕ)) where
  ι := Slot n E
  rep := walk p k n E
  P := d
  deg := n * Fintype.card E
  χ g := ∏ e, (a g e).det
  χ_unit g := IsUnit.prod_iff.mpr fun e _ =>
    (Matrix.isUnit_iff_isUnit_det _).mp ((g e).isUnit.map _)
  map_P φ x := by
    change d _ = φ.hom.toRingHom (d x)
    unfold d
    rw [map_prod]
    exact Finset.prod_congr rfl fun _ _ => (φ.hom.toRingHom.map_det _).symm
  smul_P := d_smul
  semi g x := by
    change d (run g x) = _
    simp only [d, mat_run, Matrix.det_mul, Finset.prod_mul_distrib]
  base := fun (_,i,j) => (1 : Mat n k) i j
  good := IsUnit.prod_iff.mpr fun _ _ =>
    (Matrix.isUnit_iff_isUnit_det _).mp isUnit_one
  gauge := bike p
  map_gauge _ _ _ _ := via_a fun e => by rw [a_map,bike_a,bike_a]; rfl
  equiv _ _ _ _ := via_a fun e => by rw [a_mul,bike_a,bike_a]; rfl

end Start

variable (p k n E) [ZeroCast k p] [Finite E]

public lemma linearGroup (hl : 0 < l) : LinearGroup (jet p k n E l) := by
  induction l, hl using Nat.le_induction with
  | base =>
    let := Fintype.ofFinite E
    exact ⟨tour p k n E⟩
  | succ l hl ih =>
    exact ih.of_kernel (isAffine ..) (steps _ _ _ _ hl)

end OAI.NumberTheory.Langlands.LatticeModifications.jet
