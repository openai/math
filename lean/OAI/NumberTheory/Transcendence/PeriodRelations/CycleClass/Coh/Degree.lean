module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.RationalClass

/-!
# Degrees in total cohomology
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

variable {k R : Type}

section

variable [CommRing k] [CommRing R] {H : Coh.{u} k R} {X Y Z : SchFT k}

/-- Homogeneous of a given degree. -/
def Deg (i : ℤ) (x : H.Total X) : Prop := x ∈ LinearMap.range (H.incl X i)

variable {i j : ℤ}

lemma deg_incl (x : H.g X i) : Deg i (H.incl X i x) := ⟨x,rfl⟩
lemma deg_one : Deg 0 (1 : H.Total X) := deg_incl _

lemma deg_zero : Deg i (0 : H.Total X) := Submodule.zero_mem _

namespace Deg

variable {x y : H.Total X}

lemma eq (d : Deg i x) : H.incl X _ (H.proj X i x) = x := by
  obtain ⟨x,rfl⟩ := d
  rw [proj_incl]

lemma proj_zero (d : Deg i x) (h : i ≠ j) : H.proj X j x = 0 := by
  obtain ⟨x,rfl⟩ := d
  exact H.proj_incl_ne X h x

lemma pull (d : Deg i x) (f : Y ⟶ X) : Deg i (H.pullTotal f x) := by
  obtain ⟨x,rfl⟩ := d
  rw [pullTotal_incl]; exact deg_incl _

lemma add (d : Deg i x) (e : Deg i y) : Deg i (x+y) := Submodule.add_mem _ d e
lemma sub (d : Deg i x) (e : Deg i y) : Deg i (x-y) := Submodule.sub_mem _ d e
lemma neg (d : Deg i x) : Deg i (-x) := Submodule.neg_mem _ d

lemma smul (d : Deg i x) (a : R) : Deg i (a • x) := Submodule.smul_mem _ _ d

lemma sum {ι : Type*} {s : Finset ι} {f : ι → H.Total X} (d : ∀ t ∈ s, Deg i (f t)) :
    Deg i (∑ t ∈ s, f t) := Submodule.sum_mem _ d

lemma cong (d : Deg i x) (h : i = j) : Deg j x := h ▸ d

lemma mul (d : Deg i x) (e : Deg j y) : Deg (i+j) (x*y) := by
  obtain ⟨x,rfl⟩ := d; obtain ⟨y,rfl⟩ := e
  exact ⟨_, H.incl_cup X rfl x y⟩

lemma pow (d : Deg i x) (n : ℕ) : Deg (n*i) (x^n) := by
  obtain ⟨x,rfl⟩ := d
  exact ⟨_, H.incl_pow X x n rfl⟩

lemma comm (d : Deg i x) (hi : Even i) (y : H.Total X) :
    x*y = y*x := by
  obtain ⟨x,rfl⟩ := d
  exact H.incl_commute X hi x y

lemma graded (d : Deg i x) (e : Deg j y) :
    x*y = ((i*j).negOnePow : ℤ) • (y*x) := by
  obtain ⟨x,rfl⟩ := d; obtain ⟨y,rfl⟩ := e
  rw [← H.incl_cup X rfl, H.comm, map_zsmul, incl_cup]

lemma zero (d : Deg i x) (h : Subsingleton (H.g X i)) : x = 0 := by
  obtain ⟨x,rfl⟩ := d; rw [Subsingleton.elim x 0, map_zero]

end Deg

variable {good : SchFT k → Prop}

lemma Law.pullTotal_pull (h : H.Law good)
    (hx : good X) (hy : good Y) (hz : good Z) (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    H.pullTotal f (H.pullTotal g x) = H.pullTotal (f ≫ g) x :=
  LinearMap.congr_fun (h.pullTotal_comp hx hy hz f g).symm x

lemma Law.pullTotal_pow (h : H.Law good)
    (hx : good X) (hy : good Y) (f : X ⟶ Y) (y) (n : ℕ) :
    H.pullTotal f (y^n) = H.pullTotal f y ^ n :=
  map_pow (h.pullTotalHom hx hy f) y n

end

variable [Field k] [Field R] {H : Coh.{u} k R} {X Y : SchFT k}
variable (c : H.C1)

lemma deg_prime (x : X.X) : Deg (2*cod X x) (H.prime c X x) :=
  deg_incl _

lemma deg_c (L : X.X.Line) : Deg 2 (H.cTotal c X L) :=
  deg_incl _

lemma deg_c_pow (L : X.X.Line) (n : ℕ) :
    Deg (2*n) (H.cTotal c X L ^ n) :=
  ((deg_c c L).pow n).cong (mul_comm ..)

variable {c} {good : SchFT k → Prop}

namespace C1Law

variable (l : H.C1Law c good) (hx : good X)
include l hx

lemma pull_cTotal (hy : good Y) (f : X ⟶ Y) (L : Y.X.Line) :
    H.pullTotal f (H.cTotal c Y L) = H.cTotal c X (f.hom.lineMap L) := by
  rw [cTotal, pullTotal_incl, l.pull hx hy]; rfl

lemma cTotal_mul (L M : X.X.Line) :
    H.cTotal c X (L*M) = H.cTotal c X L + H.cTotal c X M := by
  simp [cTotal, l.mul hx]

lemma cTotal_iso {L M : X.X.Line} (h : L.Isomorphic M) :
    H.cTotal c X L = H.cTotal c X M := by
  simp [cTotal, l.iso hx h]

lemma c_one : c X 1 = 0 := by simpa using l.mul hx 1 1

lemma c_inv (L : X.X.Line) : c X L⁻¹ = -c X L := by
  rw [eq_neg_iff_add_eq_zero, ← l.mul hx, inv_mul_cancel, l.c_one hx]

lemma cTotal_inv (L : X.X.Line) : H.cTotal c X L⁻¹ = -H.cTotal c X L := by
  simp [cTotal, l.c_inv hx]

end C1Law

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
