module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Splicing near-representations

A pure algebra calculation for dilated groups in the P4 collar
(§contact, variant). An actor comes with an approximate tangent
action, a matrix `a`: for product actors this rule respects
multiplication through the tag, a multiple of `d²`. We adjoin
a correction variable `x`, also a matrix, yielding an exact action [Fintype n] [DecidableEq n]
`a+d x`. There is a canonical composition rule on correction
variables, the `splice`. Through `d` it's the usual infinitesimal [Fintype n] [DecidableEq n]
product formula, otherwise it's determined by the exact action.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Splice

variable {R S n : Type} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n R

def reduce (d : R) := Ideal.Quotient.mk (Ideal.span {d})
def cut (d : R) := RingHom.mapMatrix (m := n) (reduce d)

/-- Exact action. -/
def fix (d : R) (a x : M) := a + d • x

lemma reduce_zero {d x : R} : reduce d x = 0 ↔ d ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

lemma reduce_eq {d x y : R} : reduce d x = reduce d y ↔ d ∣ x - y := by
  rw [← reduce_zero, map_sub, sub_eq_zero]

lemma cut_eq {d : R} {x y : M} :
    cut d x = cut d y ↔ ∀ i j, d ∣ x i j - y i j := by
  constructor
  · exact fun h i j => reduce_eq.mp (congrArg (fun m => m i j) h)
  · exact fun h => Matrix.ext (fun i j => reduce_eq.mpr (h i j))


lemma cut_fix (d : R) (a x : M) : cut d (fix d a x) = cut d a :=
  cut_eq.mpr fun i j => ⟨x i j, add_sub_cancel_left _ _⟩

lemma cut_down {d : R} {x y : M} (h : cut (d*d) x = cut (d*d) y) :
    cut d x = cut d y :=
  cut_eq.mpr fun _ _ => dvd_trans (dvd_mul_right d d) (cut_eq.mp h ..)

lemma sound [IsReduced R] {d : R} {a x y : M}
    (h : fix d a x = fix d a y) (g : cut d x = cut d y) : x = y := by
  ext i j
  obtain ⟨r,e⟩ := cut_eq.mp g i j
  have z : d * x i j = d * y i j :=
    congrArg (fun m => m i j) (add_left_cancel h)
  apply sub_eq_zero.mp
  apply IsReduced.eq_zero
  refine ⟨2, ?_⟩
  rw [pow_two]
  nth_rw 2 [e]
  rw [← mul_assoc, mul_comm _ d, mul_sub, z, sub_self, zero_mul]

lemma seek {d : R} {a c : M} (h : cut (d*d) a = cut (d*d) c) :
    ∃ v, fix d c v = a ∧ cut d v = 0 := by
  choose t ht using cut_eq.mp h
  let m := Matrix.of t
  refine ⟨d • m, ?_, ?_⟩

  · rw [fix, smul_smul]
    ext i j
    exact (eq_add_of_sub_eq' (ht i j)).symm
  simpa [fix] using cut_fix d 0 m

structure Good (d : R) (a b c x y z : M) : Prop where
  lift : fix d c z = fix d a x * fix d b y
  cut_eqn :
    cut d z = cut d x * cut d b + cut d a * cut d y

lemma Good.unique [IsReduced R] {d : R} {a b c x y z w : M}
    (h : Good d a b c x y z) (g : Good d a b c x y w) : z = w :=
  sound (h.lift.trans g.lift.symm) (h.cut_eqn.trans g.cut_eqn.symm)

lemma exists_good {d : R} {a b c : M} (h : cut (d*d) (a*b) = cut (d*d) c) (x y : M) :
    ∃ z, Good d a b c x y z := by
  obtain ⟨v,hv,hz⟩ := seek h
  refine ⟨v + x*b + fix d a x * y, ?_, ?_⟩
  · rw [fix, smul_add, smul_add, ← add_assoc, ← add_assoc]
    change fix d c v + d • (x*b) + _ = _
    rw [hv, ← smul_mul_assoc, ← add_mul, ← mul_smul_comm]
    exact (mul_add ..).symm
  · rw [map_add, map_add, hz, zero_add, map_mul, map_mul, cut_fix]

lemma Good.head {d : R} {a b c x y z : M} (h : Good d a b c x y z) :
    cut d c = cut d a * cut d b := by
  have e := congrArg (cut d) h.lift
  rwa [map_mul, cut_fix, cut_fix, cut_fix] at e

lemma Good.assoc [IsReduced R]
    {d : R} {a b c ab bc abc x y z xy yz l r : M}
    (h : Good d a b ab x y xy)
    (g : Good d ab c abc xy z l)
    (j : Good d b c bc y z yz)
    (k : Good d a bc abc x yz r) : l = r := by
  apply sound (d := d) (a := abc)
  · rw [g.lift,k.lift,h.lift,j.lift,mul_assoc]
  · rw [g.cut_eqn,k.cut_eqn,h.cut_eqn,j.cut_eqn,h.head,j.head,
       add_mul, mul_add, add_assoc]
    simp only [mul_assoc]

lemma map_cut (f : R →+* S) {d : R} {x y : M} (h : cut d x = cut d y) :
    cut (f d) (f.mapMatrix x) = cut (f d) (f.mapMatrix y) := by
  refine cut_eq.mpr fun i j => ?_
  change f d ∣ f (x i j) - f (y i j)
  rw [← map_sub]
  exact map_dvd f (cut_eq.mp h i j)

lemma map_fix (f : R →+* S) (d : R) (a x : M) :
    f.mapMatrix (fix d a x) = fix (f d) (f.mapMatrix a) (f.mapMatrix x) := by
  rw [fix, map_add, fix]
  exact congrArg (_ + ·) (Matrix.ext fun _ _ => map_mul f ..)

lemma Good.map {d : R} {a b c x y z : M} (h : Good d a b c x y z) (f : R →+* S) :
    Good (f d) (f.mapMatrix a) (f.mapMatrix b) (f.mapMatrix c)
      (f.mapMatrix x) (f.mapMatrix y) (f.mapMatrix z) where
  lift := by rw [← map_fix, ← map_fix, ← map_fix, ← map_mul, h.lift]
  cut_eqn := by
    have e := map_cut f (show cut d z = cut d (x*b + a*y) from by
      rw [map_add, map_mul, map_mul, h.cut_eqn])
    rwa [map_add, map_add, map_mul (f.mapMatrix), map_mul (f.mapMatrix), map_mul, map_mul] at e

lemma good_left (d : R) (a x : M) : Good d 1 a a 0 x x :=
  ⟨by simp [fix], by simp⟩
lemma good_right (d : R) (a x : M) : Good d a 1 a x 0 x :=
  ⟨by simp [fix], by simp⟩

lemma Good.bump {d : R} {a b c x y z : M} (h : Good d a b c x y z) (v : M) :
    Good d a b c x (y+v) (z + fix d a x * v) where
  lift := by
    simp only [fix, smul_add, ← add_assoc]
    rw [mul_add _ (b+_), mul_smul_comm]
    exact congrArg (· + _) h.lift
  cut_eqn := by rw [map_add, h.cut_eqn, map_mul, cut_fix, map_add, mul_add, add_assoc]

lemma exists_inverse {d : R} {a b x : M} (h : cut (d*d) (a*b) = cut (d*d) 1)
    (u : IsUnit (fix d a x)) :
    ∃ y, Good d a b 1 x y 0 := by
  obtain ⟨z,g⟩ := exists_good h x 0
  have q := g.bump ((u.unit⁻¹).val*(-z))
  rw [← mul_assoc, show fix d a x * (u.unit⁻¹).val = 1 from Units.mul_inv u.unit, one_mul,
    add_neg_cancel] at q
  exact ⟨_, q⟩

def join (d : R) (a b c x y : M) : M := by
  classical exact if h : ∃ z, Good d a b c x y z then h.choose else 0

lemma good_join {d : R} {a b c : M} (h : cut (d*d) (a*b) = cut (d*d) c) (x y : M) :
    Good d a b c x y (join d a b c x y) := by
  unfold join
  rw [dite_eq_left (exists_good h x y)]
  exact Exists.choose_spec _

end OAI.NumberTheory.Langlands.LatticeModifications.Splice

