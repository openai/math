module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLQuatCH
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLQuatBase

/-!
# Quaternion algebra lemmas

Over fields, mostly in characteristic different from 2. Part of JL for Modularity.

* Algebra maps out of a quaternion algebra into a quadratic
  Cayley–Hamilton algebra are equivalences.
* Presentations via noncommuting pairs.
* Scalar extension; density.
* Splitting and binary norms.
* Algebraic consequences of index two for binary norms.

-/

@[expose] public section
noncomputable section

open QuaternionAlgebra
open scoped Quaternion

namespace OAI.NumberTheory.Transcendence.Modularity.QA

open CH (disc M2)

/-! ## Structure -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Cayley–Hamilton data with reduced trace and reduced norm. -/
def ch (a b : R) : CH R ℍ[R,a,b] where
  tr := trd
  det := nrd
  tr_one := by simp [trd_def]
  tr_mul_comm x y := by simp [trd_def]; ring
  char := char

variable (a b : R)

def i : ℍ[R,a,b] := (Basis.self R).i
def j : ℍ[R,a,b] := (Basis.self R).j

theorem i_sq : i a b ^ 2 = a • 1 := by
  rw [sq, i, Basis.i_mul_i, zero_smul, add_zero]

theorem j_sq : j a b ^ 2 = b • 1 := by rw [sq, j, Basis.j_mul_j]

theorem ji : j a b * i a b = -(i a b * j a b) := by
  rw [i, j, Basis.i_mul_j, Basis.j_mul_i, zero_smul, zero_sub]

theorem cp_i : (ch a b).cp (i a b) = (0,-a) := by
  change (trd _, nrd _) = _
  simp [trd_def, nrd_def, i]

variable {a b} {A : Type*} [Ring A] [Algebra R A]

theorem decomp (x : ℍ[R,a,b]) :
    x.re • 1 + x.imI • i a b + x.imJ • j a b + x.imK • (i a b * j a b) = x := by
  ext <;> simp [i, j]

/-- Quaternion basis by specifying the two generators. -/
def frame {x y : A} (hx : x ^ 2 = a • 1) (hy : y ^ 2 = b • 1) (h : y*x = -(x*y)) :
    Basis A a 0 b where
  i := x
  j := y
  k := x*y
  i_mul_i := by rw [← sq, hx, zero_smul, add_zero]
  j_mul_j := by rw [← sq, hy]
  i_mul_j := rfl
  j_mul_i := by rw [zero_smul, zero_sub, h]

theorem lift_i (q : Basis A a 0 b) : q.liftHom (i a b) = q.i := by
  simp [Basis.lift, i]

theorem lift_j (q : Basis A a 0 b) : q.liftHom (j a b) = q.j := by
  simp [Basis.lift, j]

end CommRing

section Structure

variable {K A : Type*} [Field K] [NeZero (2 : K)] [Ring A] [Algebra K A] [Nontrivial A]
  (P : CH K A) {a b : K}

theorem unit_bracket (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (i a b * j a b - j a b * i a b) := by
  rw [isUnit_iff, isUnit_iff_ne_zero]
  simp [nrd_def, i, j]
  exact ⟨hb, ha, by rw [one_add_one_eq_two]; exact NeZero.ne _⟩

theorem noncomm (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : ℍ[K,a,b], x * y ≠ y * x :=
  ⟨_,_, sub_ne_zero.mp (unit_bracket ha hb).ne_zero⟩

theorem simple (ha : a ≠ 0) (hb : b ≠ 0) : IsSimpleRing ℍ[K,a,b] :=
  (ch a b).isSimpleRing (unit_bracket ha hb)

include P in
theorem bijective (ha : a ≠ 0) (hb : b ≠ 0) (f : ℍ[K,a,b] →ₐ[K] A) : Function.Bijective f :=
  (ch a b).bijective_of_unit_bracket P (unit_bracket ha hb) f

/-- Upgrade a map to an equivalence. -/
def equiv (ha : a ≠ 0) (hb : b ≠ 0) (f : ℍ[K,a,b] →ₐ[K] A) : ℍ[K,a,b] ≃ₐ[K] A :=
  AlgEquiv.ofBijective f (bijective P ha hb f)

theorem cp_map (ha : a ≠ 0) (hb : b ≠ 0) (f : ℍ[K,a,b] →ₐ[K] A) (x) :
    P.cp (f x) = (ch a b).cp x :=
  (ch a b).cp_map P (bijective P ha hb f).1 x

/-- Swap the slots. -/
def swap (ha : a ≠ 0) (hb : b ≠ 0) : ℍ[K,a,b] ≃ₐ[K] ℍ[K,b,a] :=
  equiv (ch b a) ha hb <| (frame (j_sq b a) (i_sq b a) (by rw [ji, neg_neg])).liftHom

theorem presentation (han : P.Aniso) {x y : A} (hn : x * y ≠ y * x) :
    disc (P.cp x) ≠ 0 ∧
    ∃ z : A, z ≠ 0 ∧
    ∃ e : ℍ[K, disc (P.cp x), -P.det z] ≃ₐ[K] A, e (i _ _) = P.delta x := by
  have ha : disc (P.cp x) ≠ 0 := by
    intro hd
    obtain ⟨a,rfl⟩ := (han.square_disc_iff x).mp (hd.symm ▸ IsSquare.zero)
    exact hn (by rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
  let z := P.delta x * y - y * P.delta x
  have hz : z ≠ 0 := by
    dsimp only [z, CH.delta]
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, add_sub_add_left_eq_sub,
      smul_mul_assoc, mul_smul_comm, ← smul_sub]
    exact smul_ne_zero (NeZero.ne _) (sub_ne_zero.mpr hn)
  have ht : P.tr z = 0 := (map_sub P.tr _ _).trans (sub_eq_zero.mpr (P.tr_mul_comm ..))
  have hk : z * P.delta x = -(P.delta x * z) := by
    rw [show z = _ - _ from rfl, sub_mul, mul_sub,
      mul_assoc, mul_assoc, ← mul_assoc (P.delta x) (P.delta x),
      ← sq, P.delta_sq, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, neg_sub]
  let q := frame (P.delta_sq x) (P.sq_of_tr_zero ht) hk
  exact ⟨ha, z, hz, equiv P ha (neg_ne_zero.mpr fun h => hz (han z h)) q.liftHom, lift_i q⟩

end Structure

/-! ## Scalar extension -/

section Scalar

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
  {a b : R}

/-- Coordinate-wise scalar extension. -/
def baseMap : ℍ[R,a,b] →ₐ[R] ℍ[S, algebraMap R S a, algebraMap R S b] where
  toFun x := ⟨algebraMap R S x.re, algebraMap R S x.imI,
    algebraMap R S x.imJ, algebraMap R S x.imK⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply R S ℍ[S,_,_]]
    simp [algebraMap_eq]

theorem baseMap_apply (x : ℍ[R,a,b]) :
    baseMap S x = ⟨algebraMap R S x.re, algebraMap R S x.imI,
      algebraMap R S x.imJ, algebraMap R S x.imK⟩ := rfl

theorem baseMap_i : baseMap S (i a b) = i _ _ := by simp [baseMap_apply, i]
theorem baseMap_j : baseMap S (j a b) = j _ _ := by simp [baseMap_apply, j]

theorem baseMap_trd (x : ℍ[R,a,b]) : trd (baseMap S x) = algebraMap R S (trd x) := by
  simp [trd_def, baseMap_apply, map_ofNat]

theorem baseMap_nrd (x : ℍ[R,a,b]) : nrd (baseMap S x) = algebraMap R S (nrd x) := by
  simp [nrd_def, baseMap_apply]

theorem baseMap_dense [TopologicalSpace S] [IsTopologicalRing S]
    (h : DenseRange (algebraMap R S)) : DenseRange (baseMap (a := a) (b := b) S) := by
  let e := (tupleHomeo (algebraMap R S a) (algebraMap R S b)).symm
  have h' := e.surjective.denseRange.comp (DenseRange.piMap (fun _ : Fin 4 => h)) e.continuous
  refine Dense.mono ?_ h'
  rintro _ ⟨t,rfl⟩
  exact ⟨⟨t 0,t 1,t 2,t 3⟩, rfl⟩

/-- Scalar extension property for maps out. -/
theorem extend {A : Type*} [Ring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
    (f : ℍ[R,a,b] →ₐ[R] A) :
    ∃ g : ℍ[S, algebraMap R S a, algebraMap R S b] →ₐ[S] A, ∀ x, g (baseMap S x) = f x := by
  let q := frame (x := f (i a b)) (y := f (j a b))
    (a := algebraMap R S a) (b := algebraMap R S b)
    (by rw [← map_pow, i_sq, map_smul, map_one, algebraMap_smul])
    (by rw [← map_pow, j_sq, map_smul, map_one, algebraMap_smul])
    (by rw [← map_mul, ← map_mul, ji, map_neg])
  have he : (q.liftHom.restrictScalars R).comp (baseMap S) = f := by
    apply QuaternionAlgebra.hom_ext
    · change q.liftHom (baseMap S (i a b)) = _
      rw [baseMap_i, lift_i]; rfl
    · change q.liftHom (baseMap S (j a b)) = _
      rw [baseMap_j, lift_j]; rfl
  exact ⟨q.liftHom, DFunLike.congr_fun he⟩

end Scalar

section Extension

variable {K L A : Type*} [Field K] [Field L] [Algebra K L] [NeZero (2 : L)]
  [Ring A] [Nontrivial A] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
  {a b : K}

theorem extend_equiv (P : CH L A) (ha : a ≠ 0) (hb : b ≠ 0)
    (f : ℍ[K,a,b] →ₐ[K] A) :
    ∃ g : ℍ[L, algebraMap K L a, algebraMap K L b] ≃ₐ[L] A,
      ∀ x, g (baseMap L x) = f x := by
  obtain ⟨g,h⟩ := extend L f
  exact ⟨equiv P ((map_ne_zero _).mpr ha) ((map_ne_zero _).mpr hb) g, h⟩

theorem cp_extend (P : CH L A) (ha : a ≠ 0) (hb : b ≠ 0)
    (f : ℍ[K,a,b] →ₐ[K] A) (x) :
    P.cp (f x) = ((ch a b).cp x).map (algebraMap K L) (algebraMap K L) := by
  obtain ⟨g,h⟩ := extend_equiv P ha hb f
  rw [← h, (ch ..).cp_equiv P g]
  exact Prod.ext (baseMap_trd ..) (baseMap_nrd ..)

theorem dense_extend [TopologicalSpace L] [IsTopologicalRing L]
    [TopologicalSpace A] [ContinuousAdd A] [ContinuousSMul L A]
    (P : CH L A) (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : DenseRange (algebraMap K L)) (f : ℍ[K,a,b] →ₐ[K] A) :
    DenseRange f := by
  obtain ⟨g,h⟩ := extend_equiv P ha hb f
  rw [show ⇑f = g ∘ baseMap L from funext fun x => (h x).symm]
  exact g.surjective.denseRange.comp (baseMap_dense L hd)
    (IsModuleTopology.continuous_of_linearMap g.toLinearMap)

end Extension

/-! ## Binary norms and splitting -/

section Bin

variable {R S : Type*} [CommRing R] [CommRing S]

/-- b is a binary norm for a. Equivalently for nonzero slots in
a field of characteristic different from 2, the quaternion algebra splits. -/
def Split (a b : R) : Prop := ∃ x y : R, x ^ 2 - a * y ^ 2 = b

namespace Split

variable {a b c : R}

theorem map (f : R →+* S) (h : Split a b) : Split (f a) (f b) := by
  obtain ⟨x,y,rfl⟩ := h
  exact ⟨f x, f y, by simp⟩

theorem equiv_iff (e : R ≃+* S) : Split (e a) (e b) ↔ Split a b := by
  refine ⟨fun h => ?_, map e.toRingHom⟩
  simpa using h.map e.symm.toRingHom

theorem of_square (h : IsSquare b) : Split a b := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨x,0, by simp [sq]⟩

theorem zero : Split a 0 := of_square IsSquare.zero
theorem one : Split a 1 := of_square IsSquare.one

theorem mul (h : Split a b) (k : Split a c) : Split a (b*c) := by
  obtain ⟨x,y,rfl⟩ := h
  obtain ⟨z,w,rfl⟩ := k
  exact ⟨x*z+a*y*w, x*w+y*z, by ring⟩

end Split

variable {a b x y : R}

/-- Splitting map associated to a binary norm representation. -/
def matrixFrame (h : x ^ 2 - a * y ^ 2 = b) : Basis (M2 R) a 0 b :=
  frame (x := !![0,a;1,0]) (y := !![x,-(a*y);y,-x])
    (by rw [sq, Matrix.one_fin_two]; simp)
    (by
      rw [sq, Matrix.one_fin_two, ← h]
      simp; constructor <;> constructor <;> ring)
    (by simp; constructor <;> ring)

theorem Split.nonempty_hom (h : Split a b) :
    Nonempty (ℍ[R,a,b] →ₐ[R] M2 R) := by
  obtain ⟨x,y,e⟩ := h
  exact ⟨(matrixFrame e).liftHom⟩

theorem Split.nrd (h : Split a b) (c : R) :
    ∃ z : ℍ[R,a,c], QA.nrd z = b := by
  obtain ⟨x,y,rfl⟩ := h
  exact ⟨⟨x,y,0,0⟩, by simp [nrd_def]⟩

end Bin

section Field

variable {K : Type*} [Field K] {a b c d : K}

namespace Split

theorem inv (h : Split a b) : Split a b⁻¹ := by
  by_cases hb : b = 0
  · simpa [hb] using h
  simpa [sq, ← mul_assoc, hb] using h.mul (of_square (IsSquare.sq b⁻¹))

theorem div (h : Split a b) (k : Split a c) : Split a (b/c) := by
  rw [div_eq_mul_inv]; exact h.mul k.inv

theorem binary_nonzero (h : ¬ IsSquare a) {x y : K} (he : x^2 - a*y^2 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · simpa [hy] using he
  refine (h ⟨x/y, ?_⟩).elim
  rw [← sq, div_pow, sub_eq_zero.mp he, mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]

variable [NeZero (2 : K)]

theorem of_square_left (ha : a ≠ 0) (h : IsSquare a) : Split a b := by
  obtain ⟨x,rfl⟩ := h
  have hx := left_ne_zero_of_mul ha
  have ht := NeZero.ne (2 : K)
  exact ⟨(1+b) / 2, (1-b) / (2*x), by field_simp; ring⟩

theorem of_aniso_fail (ha : a ≠ 0) (h : ¬ (ch a b).Aniso) :
    Split a b := by
  unfold CH.Aniso at h
  push Not at h
  obtain ⟨⟨x,y,z,w⟩,he,hn⟩ := h
  change QA.nrd _ = 0 at he
  rw [nrd_def] at he
  have he : x^2 - a*y^2 = b * (z^2 - a*w^2) := sub_eq_zero.mp he
  by_cases hd : z^2 - a*w^2 ≠ 0
  · rw [← (div_eq_iff hd).mpr he]
    exact div ⟨x,y,rfl⟩ ⟨z,w,rfl⟩
  rw [not_ne_iff] at hd
  rw [hd, mul_zero] at he
  apply of_square_left ha
  by_contra h
  obtain ⟨rfl,rfl⟩ := binary_nonzero h he
  obtain ⟨rfl,rfl⟩ := binary_nonzero h hd
  exact hn rfl

end Split

variable [NeZero (2 : K)]

theorem split_iff (ha : a ≠ 0) : Split a b ↔ ¬ (ch a b).Aniso := by
  refine ⟨?_, Split.of_aniso_fail ha⟩
  rintro ⟨x,y,h⟩ han
  let z : ℍ[K,a,b] := ⟨x,y,1,0⟩
  have hz : nrd z = 0 := by simp [z,nrd_def,h]
  exact one_ne_zero (congrArg imJ (han z hz))

theorem split_iff_of_equiv (ha : a ≠ 0) (hc : c ≠ 0)
    (e : ℍ[K,a,b] ≃ₐ[K] ℍ[K,c,d]) :
    Split a b ↔ Split c d := by
  rw [split_iff ha, split_iff hc, (ch ..).aniso_equiv (ch ..) e]

theorem split_symm (ha : a ≠ 0) (hb : b ≠ 0) : Split a b ↔ Split b a :=
  split_iff_of_equiv ha hb (swap ha hb)

theorem split_left_iff (ha : a ≠ 0) (hc : c ≠ 0) (h : IsSquare (a / c)) :
    Split a b ↔ Split c b := by
  by_cases hb : b = 0
  · simp [hb,Split.zero]
  rw [split_symm ha hb, split_symm hc hb]
  have hd : Split b (a / c) := Split.of_square h
  exact ⟨fun h => by simpa [ha,hc] using h.div hd,
    fun h => by simpa [hc] using hd.mul h⟩

theorem split_matrix_iff (ha : a ≠ 0) (hb : b ≠ 0) :
    Split a b ↔ Nonempty (ℍ[K,a,b] ≃ₐ[K] M2 K) := by
  constructor
  · intro h
    obtain ⟨f⟩ := h.nonempty_hom; exact ⟨equiv (CH.matrix K) ha hb f⟩
  · rintro ⟨e⟩
    rw [split_iff ha, (ch ..).aniso_equiv (CH.matrix K) e]
    intro h
    let z : M2 K := !![1,0;0,0]
    have hz := h z (by simp [z,CH.matrix_det,Matrix.det_fin_two])
    exact one_ne_zero (congrArg (fun x => x 0 0) hz)

theorem equiv_of_ratio (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : Split a (b / d)) :
    Nonempty (ℍ[K,a,b] ≃ₐ[K] ℍ[K,a,d]) := by
  obtain ⟨x,y,hxy⟩ := h
  let z : ℍ[K,a,d] := ⟨0,0,x,y⟩
  have hz : z ^ 2 = b • 1 := by
    rw [← (eq_div_iff hd).mp hxy, sq]
    ext <;> simp [z] <;> ring
  have hk : z * i a d = -(i a d * z) := by ext <;> simp [z,i]
  exact ⟨equiv (ch ..) ha hb (frame (i_sq ..) hz hk).liftHom⟩

end Field

/-! ## Fields with index two for binary norms -/

section LocalTwo

variable {K : Type*} [Field K]

def norms (a : K) : Subgroup Kˣ where
  carrier := {b | Split a b.val}
  one_mem' := Split.one
  mul_mem' := Split.mul
  inv_mem' := fun {x} hx => by simpa using (Split.inv (b := x.val) hx)

/-- The local index property. -/
def LocalTwo (K : Type*) [Field K] : Prop :=
  ∀ a : K, ¬ IsSquare a → (norms a).index = 2

variable {a b c d : K}

theorem right_ne (h : ¬ Split a b) : b ≠ 0 :=
  fun hb => h (hb.symm ▸ Split.zero)

theorem not_square_left [NeZero (2 : K)] (ha : a ≠ 0) (h : ¬ Split a b) : ¬ IsSquare a :=
  fun hs => h (Split.of_square_left ha hs)

theorem nonsquare_ne (ha : ¬ IsSquare a) : a ≠ 0 :=
  fun h => ha (h.symm ▸ IsSquare.zero)

namespace LocalTwo

theorem obstruction (H : LocalTwo K) (ha : ¬ IsSquare a) : ∃ b, ¬ Split a b := by
  obtain ⟨b,h,_⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp (H a ha)
  exact ⟨b,h⟩

theorem split_mul (H : LocalTwo K) (ha : ¬ IsSquare a) (hb : b ≠ 0) (hc : c ≠ 0) :
    Split a (b*c) ↔ (Split a b ↔ Split a c) :=
  Subgroup.mul_mem_iff_of_index_two (H a ha) (a := Units.mk0 b hb) (b := Units.mk0 c hc)

theorem joint (H : LocalTwo K) (ha : ¬ IsSquare a) (hc : ¬ IsSquare c) :
    ∃ b, ¬ Split a b ∧ ¬ Split c b := by
  obtain ⟨b,hb⟩ := H.obstruction ha
  obtain ⟨d,hd⟩ := H.obstruction hc
  by_cases h : Split c b; swap
  · exact ⟨b,hb,h⟩
  by_cases k : Split a d; swap
  · exact ⟨d,k,hd⟩
  exact ⟨b*d,
    fun e => hb (((H.split_mul ha (right_ne hb) (right_ne hd)).mp e).mpr k),
    fun e => hd (((H.split_mul hc (right_ne hb) (right_ne hd)).mp e).mp h)⟩

variable [NeZero (2 : K)]

theorem split_ratio (H : LocalTwo K) (ha : a ≠ 0) (hb : ¬ Split a b) (hd : ¬ Split a d) :
    Split a (b/d) := by
  rw [div_eq_mul_inv, H.split_mul (not_square_left ha hb) (right_ne hb)
    (inv_ne_zero (right_ne hd)), iff_of_false hb]
  intro h
  exact hd (by simpa using h.inv)

theorem nonsplit_fixed (H : LocalTwo K) (ha : a ≠ 0) (hb : ¬ Split a b) (hd : ¬ Split a d) :
    Nonempty (ℍ[K,a,b] ≃ₐ[K] ℍ[K,a,d]) :=
  equiv_of_ratio ha (right_ne hb) (right_ne hd) (H.split_ratio ha hb hd)

/-- Uniqueness of division quaternion algebra. -/
theorem nonsplit (H : LocalTwo K) (ha : a ≠ 0) (hc : c ≠ 0)
    (hb : ¬ Split a b) (hd : ¬ Split c d) :
    Nonempty (ℍ[K,a,b] ≃ₐ[K] ℍ[K,c,d]) := by
  obtain ⟨z,haz,hcz⟩ := H.joint (not_square_left ha hb) (not_square_left hc hd)
  obtain ⟨e⟩ := H.nonsplit_fixed ha hb haz
  obtain ⟨f⟩ := H.nonsplit_fixed hc hcz hd
  have hz := right_ne haz
  rw [split_symm ha hz] at haz
  rw [split_symm hc hz] at hcz
  obtain ⟨g⟩ := H.nonsplit_fixed hz haz hcz
  exact ⟨e.trans ((swap ha hz).trans (g.trans ((swap hz hc).trans f)))⟩

theorem split_extension (H : LocalTwo K) (ha : a ≠ 0) (hc : ¬ IsSquare c)
    {L : Type*} [Field L] [NeZero (2 : L)] (f : K →+* L)
    (h : IsSquare (f c)) : Split (f a) (f b) := by
  by_cases hb : Split a b
  · exact hb.map f
  obtain ⟨d,hd⟩ := H.obstruction hc
  have hc0 := nonsquare_ne hc
  obtain ⟨e⟩ := H.nonsplit ha hc0 hb hd
  let := f.toAlgebra
  obtain ⟨g,_⟩ := extend_equiv (ch ..) ha (right_ne hb) ((baseMap L).comp e.toAlgHom)
  have hf := (map_ne_zero f).mpr hc0
  exact (split_iff_of_equiv ((map_ne_zero f).mpr ha) hf g).mpr (Split.of_square_left hf h)

end LocalTwo

end LocalTwo

/-! ## Quadratic embeddings -/

open Matrix in
/-- A quadratic splitting field embeds (division case). -/
theorem embeds_of_split {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a b : K} (han : (ch a b).Aniso) (hL : Module.finrank K L = 2)
    (h : Split (algebraMap K L a) (algebraMap K L b)) :
    Nonempty (L →ₐ[K] ℍ[K,a,b]) := by
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  obtain ⟨f⟩ := h.nonempty_hom
  let g := (f.restrictScalars K).comp (baseMap L)
  obtain ⟨v,hv⟩ := exists_ne (0 : Fin 2 → L)
  let e : ℍ[K,a,b] →ₗ[K] (Fin 2 → L) :=
    { toFun := fun x => g x *ᵥ v
      map_add' := fun x y => by rw [map_add, add_mulVec]
      map_smul' := fun c x => by rw [map_smul, smul_mulVec]; rfl }
  have hi : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hn
    exact hv (mulVec_injective_of_isUnit ((han.isUnit hn).map g)
      (hx.trans (mulVec_zero _).symm))
  have hs : Function.Surjective e :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_eq_four, Module.finrank_pi_fintype]; simp [hL])).mp hi
  choose φ hφ using fun r : L => hs (r • v)
  have he : e 1 = v := by change g 1 *ᵥ _ = _; rw [map_one, one_mulVec]
  refine ⟨{
    toFun := φ
    map_one' := hi (by rw [hφ, one_smul, he])
    map_zero' := hi (by rw [hφ, zero_smul, map_zero])
    map_add' := fun r s => hi (by rw [map_add, hφ, hφ, hφ, add_smul])
    commutes' := fun c => hi (by
      rw [hφ, algebraMap_smul, Algebra.algebraMap_eq_smul_one, map_smul, he])
    map_mul' := fun r s => hi ?_
  }⟩
  rw [hφ]
  change ∀ r, g (φ r) *ᵥ v = r • v at hφ
  change _ = g _ *ᵥ v
  rw [map_mul, ← mulVec_mulVec, hφ, mulVec_smul, hφ, smul_smul, mul_comm r]

end OAI.NumberTheory.Transcendence.Modularity.QA

namespace OAI.NumberTheory.Transcendence.Modularity.Dq

variable (q : Nat.Primes)

abbrev ch : CH ℚ_[q] (Alg q) := QA.ch ..

theorem aniso : (ch q).Aniso := fun x => (nrd_eq_zero q x).mp

theorem not_split : ¬ QA.Split (d q) (-(q : ℚ_[q])) := by
  rw [QA.split_iff (d_ne_zero q), not_not]
  exact aniso q

theorem noncomm : ∃ x y : Alg q, x * y ≠ y * x :=
  QA.noncomm (d_ne_zero q) (QA.right_ne (not_split q))

theorem conjugacy : (ch q).Conjugacy := (aniso q).conjugacy (noncomm q)

theorem disc_nonsquare {x : Dq q} (hx : x ∉ Subgroup.center (Dq q)) :
    ¬ IsSquare (CH.disc ((ch q).cp x.val)) := by
  rw [(aniso q).square_disc_iff]
  rintro ⟨a,ha⟩
  refine hx (Subgroup.mem_center_iff.mpr fun y => Units.ext ?_)
  rw [Units.val_mul, Units.val_mul, ha, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]

theorem d_nonsquare : ¬ IsSquare (d q) := QA.not_square_left (d_ne_zero q) (not_split q)

theorem not_split_q : ¬ QA.Split (d q) (q : ℚ_[q]) := by
  rintro ⟨x,y,h⟩
  have hz : (q : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr q.2.ne_zero
  obtain ⟨u,hu⟩ : ∃ u : ℚ_[q], ‖(q : ℚ_[q])‖ = ‖u ^ 2‖ := by
    rw [← h, d_spec]
    rcases max_choice ‖x-y‖ ‖2*y‖ with he | he <;>
      rw [he] <;> exact ⟨_,(norm_pow ..).symm⟩
  have hne : u ^ 2 ≠ 0 := by rwa [← norm_ne_zero_iff, ← hu, norm_ne_zero_iff]
  rw [Padic.norm_eq_zpow_neg_valuation hz, Padic.norm_eq_zpow_neg_valuation hne,
    Padic.valuation_p, Padic.valuation_pow] at hu
  have hq : (1 : ℝ) < q := by exact_mod_cast q.2.one_lt
  have := (zpow_right_strictMono₀ hq).injective hu
  omega

theorem surjective_nrd (H : QA.LocalTwo ℚ_[q]) : Function.Surjective (nrd q) := by
  intro x
  have aux (a : ℚ_[q]ˣ) (h : QA.Split (d q) a.val) : a ∈ (nrd q).range := by
    obtain ⟨z,hz⟩ := h.nrd (-(q : ℚ_[q]))
    have hu : IsUnit z := by rw [QA.isUnit_iff,hz]; exact a.isUnit
    exact ⟨hu.unit, Units.ext hz⟩
  by_cases hx : QA.Split (d q) x.val
  · exact aux x hx
  let y := nrd q (uniformizer q)
  change x ∈ (nrd q).range
  rw [← div_mul_cancel x y]
  exact mul_mem (aux _ (by
    rw [Units.val_div_eq_div_val, nrd_uniformizer]
    exact H.split_ratio (d_ne_zero q) hx (not_split_q q))) ⟨_,rfl⟩

end OAI.NumberTheory.Transcendence.Modularity.Dq
