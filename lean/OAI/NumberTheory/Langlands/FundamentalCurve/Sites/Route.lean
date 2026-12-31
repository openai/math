module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Cabin

/-!
# Matrices on totals
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

variable {S T U ι j n : Type}

/-- A block matrix with one selected input block per output block. -/
def route [DecidableEq S] (r : T → S) (m : T → Matrix j ι ℂ) :
    Matrix (T × j) (S × ι) ℂ :=
  Matrix.of fun ti sa => if r ti.1 = sa.1 then m ti.1 ti.2 sa.2 else 0

theorem route_apply [DecidableEq S] (r : T → S) (m : T → Matrix j ι ℂ)
    (t b s a) :
    route r m (t,b) (s,a) = if r t = s then m t b a else 0 := rfl

theorem route_one [DecidableEq S] [DecidableEq ι] :
    route (id : S → S) (fun _ => (1 : Matrix ι ι ℂ)) = 1 := by
  ext ⟨s,a⟩ ⟨t,b⟩
  by_cases h : s = t <;> simp [h, route_apply, Matrix.one_apply]

theorem route_eval [DecidableEq S] [Fintype S] [Fintype ι]
    {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (r : T → S) (m : T → Matrix j ι ℂ) (v : S × ι → M) (t b) :
    ∑ z, route r m (t,b) z • v z = ∑ a, m t b a • v (r t, a) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (r t)]
  · simp [route_apply]
  · intros; simp [route_apply, Ne.symm ‹_›]
  · simp


theorem route_mul [DecidableEq S] [DecidableEq T] [Fintype T] [Fintype j]
    (q : U → T) (m : U → Matrix n j ℂ) (r : T → S) (l : T → Matrix j ι ℂ) :
    route q m * route r l = route (fun u => r (q u)) (fun u => m u * l (q u)) := by
  ext ⟨u,b⟩ ⟨s,a⟩
  rw [Matrix.mul_apply, route_apply]
  refine (route_eval q m (fun z => route r l z (s,a)) u b).trans ?_
  split <;> simp [route_apply, *, Matrix.mul_apply]

theorem route_continuous [DecidableEq S] {α : Type*} [TopologicalSpace α]
    {r : α → T → S} {m : α → T → Matrix j ι ℂ}
    (hr : IsLocallyConstant r) (hm : Continuous m) :
    Continuous (fun x => route (r x) (m x)) := by
  have h (q : T → S) : Continuous (fun x => route q (m x)) := by
    apply continuous_matrix
    rintro ⟨t,b⟩ ⟨s,a⟩
    simp only [route_apply]
    split
    · exact (((continuous_apply t).comp hm).matrix_elem b a)
    · exact continuous_const
  exact continuous_read (continuous_pi h) hr


variable [Fintype ι] [DecidableEq ι] [DecidableEq S]

/-- Matrix copying blocks to a new sheet indexing. -/
def copies (ι : Type) [DecidableEq ι] (r : T → S) :=
  route r (fun _ => (1 : Matrix ι ι ℂ))

theorem copies_mul [DecidableEq T] [Fintype T] (q : U → T) (r : T → S) :
    copies ι q * copies ι r = copies ι (r ∘ q) := by
  simp [copies,route_mul, Function.comp_def]

namespace Cabin

def total (x : Cabin S ι) :=
  route (fun t => x.perm⁻¹ t) (fun t => (x.mat (x.perm⁻¹ t)).val)

theorem total_apply (x : Cabin S ι) (t b s a) :
    x.total (t,b) (s,a) = if x.perm s = t then (x.mat s).val b a else 0 := by
  rw [total, route_apply]
  by_cases h : x.perm s = t
  · subst t; simp
  · have h' : x.perm⁻¹ t ≠ s := by rintro rfl; simp at h
    simp [h,h']

theorem total_one : total (1 : Cabin S ι) = 1 := by
  simpa +unfoldPartialApp [total,id] using (route_one (S := S) (ι := ι))

theorem total_mul [Fintype S] (x y : Cabin S ι) :
    (x*y).total = x.total * y.total := by
  simp [total, route_mul]

theorem continuous_total : Continuous (total : Cabin S ι → _) := by
  apply route_continuous ((locallyDiscrete continuous_perm).comp (fun p t => p⁻¹ t))
  exact continuous_pi fun t => Units.continuous_val.comp
    (continuous_read continuous_mat ((locallyDiscrete continuous_perm).comp (fun p => p⁻¹ t)))


variable [Fintype S]

def flat : Cabin S ι →ₜ* FrameGL (S × ι) where
  toFun x := ⟨x.total, x⁻¹.total,
    by rw [← total_mul, mul_inv_cancel, total_one],
    by rw [← total_mul, inv_mul_cancel, total_one]⟩
  map_one' := Units.ext total_one
  map_mul' x y := Units.ext (total_mul x y)
  continuous_toFun := Units.continuous_iff.mpr
    ⟨continuous_total, continuous_total.comp continuous_inv⟩

/-- Flatten a bundle morphism over the same sheet set. -/
theorem natural [Fintype j] [DecidableEq j]
    (x : Cabin S ι) (y : Cabin S j) (e : x.perm = y.perm)
    (m m' : S → Matrix j ι ℂ)
    (h : ∀ s, m (x.perm s) * (x.mat s).val = (y.mat s).val * m' s) :
    route id m * x.total = y.total * route id m' := by
  rw [total,total,route_mul,route_mul, ← e]
  congr 1
  funext t
  simpa using h (x.perm⁻¹ t)

/-- Flatten pullback on sheets. -/
theorem replicate [Fintype T] [DecidableEq T]
    (x : Cabin S ι) (y : Cabin T ι) (r r' : T → S)
    (e : ∀ t, r (y.perm t) = x.perm (r' t))
    (h : ∀ t, x.mat (r' t) = y.mat t) :
    copies ι r * x.total = y.total * copies ι r' := by
  have i t : x.perm⁻¹ (r t) = r' (y.perm⁻¹ t) := by
    apply EquivLike.injective x.perm; simp only [← e, Shuffle.apply_inv_apply]
  simp [copies,total,route_mul,i,h]


theorem trivial_of_flat (x : Cabin S ι) (p : x.perm = 1) (h : flat x = 1) : x = 1 := by
  refine Cabin.ext p (funext fun s => Units.ext ?_)
  have eq : x.total = (1 : Cabin S ι).total := by
    rw [total_one]
    exact congrArg Units.val h
  ext b a
  simpa [total_apply,p] using congrArg (fun m => m (s,b) (s,a)) eq

end Cabin
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
