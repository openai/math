module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Tent

/-!
# Matrix certificates

For each pair of potential cells there is an affine bill on the first
side and an affine bill on the second, with common slope. This
specifies three lists: row maxima on the first side, column maxima
on the second, and output bills entrywise (add scores, same slope).
The three tents are the positive parts of list minima.

One row (resp. column) has all scores positive; it protects zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Finset

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def bouquet (f : I → Image) := univ.sup' univ_nonempty f

def canopy (f : I → Image) := univ.inf' univ_nonempty f ⊔ 0

section
variable (f : I → Image)

lemma bouquet_le (x y) :
    bouquet f x ≤ y ↔ ∀ i, f i x ≤ y := by simp [bouquet]

lemma bouquet_ge (i) : f i ≤ bouquet f := le_sup' _ (mem_univ i)

lemma canopy_le (i) : canopy f ≤ f i ⊔ 0 :=
  sup_le_sup (inf'_le _ (mem_univ i)) le_rfl

lemma le_canopy (x y) : y ≤ canopy f x ↔ ∀ i, y ≤ max (f i x) 0 := by
  simp only [canopy,Pi.sup_apply,Pi.zero_apply,Finset.inf'_apply,le_max_iff,le_inf'_iff,mem_univ,true_implies]
  by_cases h : y ≤ 0 <;> simp [h]

lemma canopy_mk (g : Image) (h : ∀ x y, y ≤ g x ↔ ∀ i, y ≤ max (f i x) 0) :
    g = canopy f := by ext x; exact eq_of_forall_le_iff (fun y => (h ..).trans (le_canopy ..).symm)

lemma bouquet_sub (g : Image) : bouquet (fun i => f i - g) = bouquet f - g := by
  ext
  refine eq_of_forall_ge_iff fun _ => ?_
  simp only [bouquet_le,Pi.sub_apply,sub_le_iff_le_add]

lemma bouquet_smul {t : ℝ} (ht : 0 < t) : bouquet (fun i => t • f i) = t • bouquet f := by
  ext
  refine eq_of_forall_ge_iff fun _ => ?_
  simp only [bouquet_le,Pi.smul_apply,smul_eq_mul,← le_div_iff₀' ht]

lemma canopy_smul {t : ℝ} (ht : 0 < t) : canopy (fun i => t • f i) = t • canopy f := by
  ext
  refine eq_of_forall_le_iff fun _ => ?_
  rw [le_canopy,Pi.smul_apply,smul_eq_mul,← div_le_iff₀' ht, le_canopy]
  simp [div_le_iff₀' ht,mul_max_of_nonneg _ _ ht.le]

variable {f}

lemma bouquet_beam (h : ∀ i, Beam (f i)) : Beam (bouquet f) :=
  sup'_induction _ f (p := Beam) (fun _ u _ => u.sup) (fun i _ => h i)


lemma bouquet_ramp (h : ∀ i, Ramp (f i)) : Ramp (bouquet f) :=
  sup'_induction _ f (p := Ramp) (fun _ u _ => u.sup) (fun i _ => h i)

lemma canopy_tent (h : ∀ i, Ramp (f i)) (e : ∃ i, Beam (f i)) : Tent (canopy f) :=
  let ⟨i,b⟩ := e
  ⟨(inf'_induction _ f (p := Sails) (fun _ u _ => u.inf)
    (fun i _ => .ramp (h i))).sup .zero,le_sup_right,_,b,canopy_le f i⟩

end
structure Stamp where
  slope : Profile
  pilot : Pilot slope
  a : ℝ
  b : ℝ

structure Plan (I J : Type) where
  cell : I → J → Stamp
  left : ∃ i, ∀ j, 0 < (cell i j).a
  right : ∃ j, ∀ i, 0 < (cell i j).b

namespace Stamp
variable (s : Stamp)
def L := sharp s.slope s.a
def R := sharp s.slope s.b
def O := sharp s.slope (s.a+s.b)

def scale (t : ℝ) : Stamp := ⟨_,s.pilot.smul t,t*s.a,t*s.b⟩

lemma smul_L (t) : (s.scale t).L = t • s.L := by
  ext; simp [scale,L,sharp,rate,mul_sub,mul_div_assoc]
lemma smul_R (t) : (s.scale t).R = t • s.R := by
  ext; simp [scale,R,sharp,rate,mul_sub,mul_div_assoc]

lemma smul_O (t) : (s.scale t).O = t • s.O := by
  ext; simp [scale,O,sharp,rate,mul_sub,mul_div_assoc,← mul_add]

end Stamp

namespace Plan
variable (C : Plan I J)

def row := fun i => bouquet fun j => (C.cell i j).L
def col := fun j => bouquet fun i => (C.cell i j).R
def dot := fun (e : I × J) => (C.cell e.1 e.2).O

def f := canopy C.row
def g := canopy C.col
def h := canopy C.dot

lemma tent_f : Tent C.f :=
  let ⟨i,t⟩ := C.left
  canopy_tent (fun _ => bouquet_ramp (fun _ => .sharp _ (Stamp.pilot _)))
    ⟨i,bouquet_beam fun j => .sharp (Stamp.pilot _) (t j)⟩

lemma tent_g : Tent C.g :=
  let ⟨j,t⟩ := C.right
  canopy_tent (fun _ => bouquet_ramp (fun _ => .sharp _ (Stamp.pilot _)))
    ⟨j,bouquet_beam fun i => .sharp (Stamp.pilot _) (t i)⟩

lemma tent_h : Tent C.h :=
  let ⟨i,t⟩ := C.left
  let ⟨j,v⟩ := C.right
  canopy_tent (fun _ => .sharp _ (Stamp.pilot _))
    ⟨⟨i,j⟩,.sharp (Stamp.pilot _) (add_pos (t _) (v _))⟩

lemma le : C.h ≤ C.f := by
  obtain ⟨j,t⟩ := C.right
  refine fun x => (le_canopy ..).mpr fun i =>
    le_trans (canopy_le C.dot ⟨i,j⟩ x) (max_le_max (le_trans ?_
      (bouquet_ge (fun k => (C.cell i k).L) j x)) le_rfl)
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_right (le_add_of_nonneg_right (t i).le)
    (radius_pos x).le)

variable {t : ℝ}
def scale (ht : 0 < t) : Plan I J where
  cell i j := (C.cell i j).scale t
  left := C.left.imp (fun _ k j => mul_pos ht (k j))
  right := C.right.imp (fun _ k i => mul_pos ht (k i))

lemma scale_f (ht : 0 < t) : (C.scale ht).f = t • C.f := by
  unfold f row
  simp only [scale,Stamp.smul_L,bouquet_smul _ ht,canopy_smul _ ht]
lemma scale_g (ht : 0 < t) : (C.scale ht).g = t • C.g := by
  unfold g col
  simp only [scale,Stamp.smul_R,bouquet_smul _ ht,canopy_smul _ ht]
lemma scale_h (ht : 0 < t) : (C.scale ht).h = t • C.h := by
  unfold h dot
  simp only [scale,Stamp.smul_O,canopy_smul _ ht]

end Plan
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
