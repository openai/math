module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Voice
import Mathlib.Tactic.Abel

/-!
# Unit rows and shears
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

section
variable {S ι : Type} [CommRing S] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma replace_one {x y : ι → S} (j : ι) (h : ∀ k, k ≠ j → y k = x k) :
    y = x + Pi.single j (y j - x j) := by
  funext k
  by_cases e : k = j <;> simp [e, h]

lemma dot_replace (v : ι → S) {x y : ι → S} (j) (h : ∀ k, k ≠ j → y k = x k) :
    v ⬝ᵥ y = v ⬝ᵥ x + v j * (y j - x j) := by
  nth_rw 1 [replace_one j h]
  rw [dotProduct_add, dotProduct_single]

/-- Coordinate replacement by a unit row. -/
def slide (j : ι) (v : ι → S) (h : v j = 1) :
    (ι → S) ≃ₗ[S] (ι → S) where
  toFun x := x + Pi.single j (v ⬝ᵥ x - x j)
  invFun y := y + Pi.single j (y j - v ⬝ᵥ y)
  map_add' x y := by rw [dotProduct_add, Pi.add_apply, add_sub_add_comm, Pi.single_add]; abel
  map_smul' c x := by
    simp only [RingHom.id_apply, dotProduct_smul, Pi.smul_apply, smul_add,
      ← Pi.single_smul, smul_sub]
  left_inv x := by
    simp only [dotProduct_add, dotProduct_single, h, one_mul, Pi.add_apply, Pi.single_eq_same]
    rw [add_assoc, ← Pi.single_add]
    rw [show v ⬝ᵥ x - x j + (_ - _) = 0 by abel]
    simp
  right_inv y := by
    simp only [dotProduct_add, dotProduct_single, h, one_mul, Pi.add_apply, Pi.single_eq_same]
    rw [add_assoc, ← Pi.single_add]
    rw [show y j - v ⬝ᵥ y + (_ - _) = 0 by abel]
    simp

lemma slide_self (j) (v : ι → S) (h) (x) : slide j v h x j = v ⬝ᵥ x := by simp [slide]
lemma slide_other (j) (v : ι → S) (h) (x) {k} (hk : k ≠ j) :
    slide j v h x k = x k := by simp [slide, hk]

lemma dot_slide (w : ι → S) (j) (v) (h) (x) :
    w ⬝ᵥ slide j v h x = (w + w j • (v - Pi.single j 1)) ⬝ᵥ x := by
  rw [dot_replace w j (fun k hk => slide_other j v h x hk), slide_self, add_dotProduct,
    smul_dotProduct, sub_dotProduct, single_dotProduct, one_mul, smul_eq_mul]

end

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R]

namespace Rig

/-- A lifted unit row. -/
structure Line (b : Rig U R ι) (j : ι) where
  coef (i : I) : ι → (b i).g.S
  pivot (i) : coef i j = 1

variable {b : Rig U R ι} {j : ι}

def Line.Lifts (v : b.Line j) (w : ι → R) : Prop :=
  ∀ i k, (b i).g.red (v.coef i k) = w k

variable [DecidableEq ι]

def single (b : Rig U R ι) (j) : b.Line j :=
  ⟨fun _ => Pi.single j 1, fun _ => Pi.single_eq_same ..⟩

namespace Line

variable [Fintype ι] (v : b.Line j)

def shear : b.Auto := fun i => slide _ _ (v.pivot i)

lemma self (i x) : v.shear i x j = v.coef i ⬝ᵥ x := slide_self ..

lemma other (i x) {k} (hk : k ≠ j) : v.shear i x k = x k := slide_other _ _ _ _ hk

lemma dot (i w x) :
    w ⬝ᵥ v.shear i x = (w + w j • (v.coef i - Pi.single j 1)) ⬝ᵥ x :=
  dot_slide ..

/-- Dynamic reading endpoint via literal substitution. -/
def endpoint (u : b.Sensor) : b.End := b.move v.shear (b.row j u)

end Line
end Rig

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
