module
public import OAI.NumberTheory.RankCircuits.Marker.Linear

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Matrix

variable {I : Obj} [HIdx I]

theorem hmvec_one (x : I ⟶ᵢ ℝˢ) : hmvec 1 x = x := by standardize; exact one_mulVec _

theorem ext_hmvec {A B : HMatrix I I ℝ}
    (h : ∀ x, hmvec A x = hmvec B x) : A = B := by
  standardize with h
  classical
  ext i j
  simpa using congrFun (h (Pi.single j 1)) i

/-- Matrix to GL, checked invertibility. -/
@[internal] def asGL (A : HMatrix I I ℝ) : HGL I ℝ :=
  ★ᵢ[I](by classical exact if h : IsUnit A then h.unit else 1)

theorem asGL_eq {A B : HMatrix I I ℝ} (h : A * B = 1) : hm (asGL A) = A := by
  standardize with h
  have : IsUnit A := IsUnit.of_mul_eq_one _ h
  rw [dite_eq_left this]; rfl

namespace Window2

variable (i j : I) (a b c d : ℝˢ)

@[internal] def mat : HMatrix I I ℝ :=
  ★ᵢ[I](Matrix.of fun k =>
    if k = i then Pi.single i a + Pi.single j b
    else if k = j then Pi.single i c + Pi.single j d
    else Pi.single k 1)

variable (x : I ⟶ᵢ ℝˢ)

theorem top : hmvec (mat i j a b c d) x i = a*x i + b*x j := by
  standardize; simp [mulVec,add_dotProduct,-Pi.add_apply]

variable {i j}

theorem bot (ne : i ≠ j) : hmvec (mat i j a b c d) x j = c*x i + d*x j := by
  standardize with ne; simp [mulVec,add_dotProduct,-Pi.add_apply,Ne.symm ne]

theorem away {k : I} (ki : k ≠ i) (kj : k ≠ j) : hmvec (mat i j a b c d) x k = x k := by
  standardize with ki kj; simp [mulVec,ki,kj]

theorem detone (ne : i ≠ j) (h : a*d - b*c = 1) :
    mat i j a b c d * mat i j d (-b) (-c) a = 1 := by
  apply ext_hmvec
  intro x
  rw [hmvec_mul,hmvec_one]
  apply arr_ext
  intro k
  by_cases ki : k = i
  · rw [ki,top,top,bot (ne := ne)]
    linear_combination (x i)*h
  by_cases kj : k = j
  · rw [kj,bot (ne := ne),top,bot (ne := ne)]
    linear_combination (x j)*h
  simp [away (ki := ki) (kj := kj)]

theorem trans (ne : i ≠ j) : htrans (mat i j a b c d) = mat i j a c b d := by
  standardize with ne
  ext k l
  have split' (p : I) : p = i ∨ p = j ∨ (p ≠ i ∧ p ≠ j) := by grind
  rcases split' k with e | e | e <;> rcases split' l with f | f | f <;>
    simp [e,f,ne,Ne.symm ne,Pi.single_apply]
  simp [eq_comm]

theorem off {p : IPred I} (hi : i ∈ p) (hj : j ∈ p) (k l : I)
    (h : k ∉ p ∨ l ∉ p) :
    mat i j a b c d k l = hm (1 : HGL I ℝ) k l := by
  standardize with hi hj h
  rcases h with h | h
  · have ki : k ≠ i := fun e => h (e ▸ hi)
    have kj : k ≠ j := fun e => h (e ▸ hj)
    simp [ki,kj, Matrix.one_apply,Pi.single_apply]
    simp [eq_comm]
  · have li : l ≠ i := fun e => h (e ▸ hi)
    have lj : l ≠ j := fun e => h (e ▸ hj)
    by_cases ki : k = i
    · simp [ki,li,lj,li.symm]
    by_cases kj : k = j
    · subst k; simp [ki,li,lj,lj.symm]
    simp [ki,kj,Matrix.one_apply,Pi.single_apply]
    simp [eq_comm]

end Window2

variable (i j : I) (c s t : ℝˢ)

/-- Plane rotation: i column (c,s), j column (-s,c). -/
@[internal] def plane : HGL I ℝ :=
  asGL (Window2.mat i j c (-s) s c)

/-- Triangular shear: t at (i,j). -/
@[internal] def slider : HGL I ℝ :=
  asGL (Window2.mat i j 1 t 0 1)

variable {i j c s t}

section
variable (ne : i ≠ j) (h : c^2 + s^2 = 1)
include ne h

theorem hm_plane : hm (plane i j c s) = Window2.mat i j c (-s) s c :=
  asGL_eq (Window2.detone _ _ _ _ ne (by linear_combination h))

theorem plane_off {p : IPred I} (hi : i ∈ p) (hj : j ∈ p) :
    FixedOff p (plane i j c s) := by
  unfold FixedOff; rw [hm_plane ne h]; exact Window2.off _ _ _ _ hi hj

theorem plane_turn : Turn (plane i j c s) := by
  rw [turn_iff, hm_plane ne h, Window2.trans _ _ _ _ ne]
  simpa using Window2.detone c s (-s) c ne (by linear_combination h)

theorem plane_inv : (plane i j c s)⁻¹ = plane i j c (-s) := by
  apply hm_injective
  rw [← (plane_turn ne h), hm_plane ne h, Window2.trans _ _ _ _ ne,
    hm_plane ne (by simpa using h),neg_neg]

variable (x : I ⟶ᵢ ℝˢ)

theorem plane_i : hmvec (hm (plane i j c s)) x i = c*x i - s*x j := by
  rw [hm_plane ne h,Window2.top,neg_mul, sub_eq_add_neg]

theorem plane_j : hmvec (hm (plane i j c s)) x j = s*x i + c*x j := by
  rw [hm_plane ne h]; exact Window2.bot _ _ _ _ x ne

theorem plane_k {k : I} (ki : k ≠ i) (kj : k ≠ j) :
    hmvec (hm (plane i j c s)) x k = x k := by
  rw [hm_plane ne h]; exact Window2.away _ _ _ _ x ki kj

end

section
variable (ne : i ≠ j)
include ne

theorem hm_slider : hm (slider i j t) = Window2.mat i j 1 t 0 1 :=
  asGL_eq (Window2.detone _ _ _ _ ne (by simp))

theorem slider_inv : (slider i j t)⁻¹ = slider i j (-t) := by
  symm
  apply eq_inv_of_mul_eq_one_right
  apply hm_injective
  rw [hm_mul,hm_slider ne,hm_slider ne,hm_one]
  simpa using Window2.detone 1 t 0 1 ne (by simp)

theorem slider_i (x : I ⟶ᵢ ℝˢ) : hmvec (hm (slider i j t)) x i = x i + t*x j := by
  rw [hm_slider ne,Window2.top,one_mul]

theorem slider_k (x : I ⟶ᵢ ℝˢ) {k : I} (ki : k ≠ i) :
    hmvec (hm (slider i j t)) x k = x k := by
  rw [hm_slider ne]
  by_cases kj : k = j
  · rw [kj,Window2.bot _ _ _ _ _ ne,zero_mul,one_mul,zero_add]
  · exact Window2.away _ _ _ _ x ki kj

theorem slider_row_i :
    hrow (hm (slider i j t)) i = hsingle i 1 + hsingle j t := by
  rw [hm_slider ne]
  standardize; funext; simp

theorem slider_row_k {k : I} (ki : k ≠ i) :
    hrow (hm (slider i j t)) k = hsingle k 1 := by
  rw [hm_slider ne]
  standardize with ki; funext; by_cases kj : k = j
  · subst k; simp [ki]
  · simp [ki,kj]

end

end OAI.NumberTheory.RankCircuits.NSA
