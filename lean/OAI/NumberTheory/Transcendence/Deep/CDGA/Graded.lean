module

public import OAI.NumberTheory.Transcendence.Deep.CDGA.Ideal
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Direct sum grading

`A.Graded` means that our designated homogeneous subgroups sum directly
to the total ring. Equivalently they define a Mathlib graded ring.
`h.proj i` is projection via this structure.

`A.stupid i` is the subgroup spanned by degrees ≥ i, becoming a dg ideal
in the graded/nonnegative case. More generally we build graded dg ideals
by specifying subgroups of the pieces.

`A.Graded` is a predicate and is passed explicitly, so that no typeclass
lookup depends on the syntactic spelling of a composite CDGA.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence

namespace GA
variable {A B : GA} {i j : ℤ}

/-- Direct sum grading. -/
@[expose, implicit_reducible] public def Graded (A : GA) : Prop :=
  DirectSum.IsInternal A.deg

public section
namespace Graded

variable (h : A.Graded)

@[expose, implicit_reducible] def gradedRing : GradedRing A.deg where
  toDecomposition := h.chooseDecomposition _
  one_mem := A.one_mem
  mul_mem := @GA.mul_mem A

lemma of_gradedRing [GradedRing A.deg] : A.Graded :=
  DirectSum.Decomposition.isInternal _

include h in
@[elab_as_elim] lemma induction {p : A → Prop} (x : A)
    (mem : ∀ i x, x ∈ A.deg i → p x)
    (add : ∀ x y, p x → p y → p (x + y)) : p x :=
  letI := h.gradedRing
  DirectSum.Decomposition.inductionOn A.deg
    (mem 0 _ (zero_mem _)) (fun m => mem _ _ m.property) add x

/-- Canonical projection in the direct sum grading. -/
def proj (i : ℤ) : A →+ A :=
  letI := h.gradedRing
  GradedRing.proj A.deg i

lemma proj_eq (i : ℤ) :
    letI := h.gradedRing
    h.proj i = GradedRing.proj A.deg i := by
  rw [proj]

lemma proj_apply (i : ℤ) (x : A) :
    letI := h.gradedRing
    h.proj i x = (DirectSum.decompose A.deg x i : A) := by
  let := h.gradedRing
  rw [h.proj_eq]; exact GradedRing.proj_apply A.deg i x

@[simp] lemma proj_mem (i : ℤ) (x : A) : h.proj i x ∈ A.deg i := by
  rw [h.proj_apply]
  exact Subtype.property _

lemma proj_of_mem {x : A} (hx : x ∈ A.deg i) : h.proj i x = x := by
  let := h.gradedRing
  rw [h.proj_apply]
  exact DirectSum.decompose_of_mem_same _ hx

lemma proj_ne {x : A} (hx : x ∈ A.deg i) (e : i ≠ j) : h.proj j x = 0 := by
  let := h.gradedRing
  rw [h.proj_apply]
  exact DirectSum.decompose_of_mem_ne _ hx e

lemma proj_single {x : A} (hx : x ∈ A.deg i) (j : ℤ) :
    h.proj j x = if i = j then x else 0 := by
  split
  · subst j; exact h.proj_of_mem hx
  · exact h.proj_ne hx ‹_›

@[simp] lemma proj_proj (x : A) : h.proj i (h.proj i x) = h.proj i x :=
  h.proj_of_mem (h.proj_mem _ _)

@[simp] lemma proj_coe (x : A.Piece i) : h.proj i x = x := h.proj_of_mem x.property

lemma ext {x y : A} (e : ∀ i, h.proj i x = h.proj i y) : x = y := by
  let := h.gradedRing
  apply (DirectSum.decompose A.deg).injective
  apply DFinsupp.ext
  intro i
  exact Subtype.ext ((h.proj_apply i x).symm.trans ((e i).trans (h.proj_apply i y)))

open Classical in
def support (x : A) : Finset ℤ :=
  letI := h.gradedRing
  (DirectSum.decompose A.deg x).support

@[simp] lemma mem_support {x : A} : i ∈ h.support x ↔ h.proj i x ≠ 0 := by
  classical
  let := h.gradedRing
  rw [h.proj_eq]
  exact GradedRing.mem_support_iff A.deg x i

@[simp] lemma sum_support (x : A) : ∑ i ∈ h.support x, h.proj i x = x := by
  classical
  let := h.gradedRing
  simp only [h.proj_apply]
  exact DirectSum.sum_support_decompose A.deg x

lemma mem_of_proj_mem {S : Type*} [SetLike S A] [AddSubmonoidClass S A]
    {s : S} {x : A} (hx : ∀ i, h.proj i x ∈ s) : x ∈ s :=
  h.sum_support x ▸ sum_mem (fun i (_ : i ∈ h.support x) => hx i)

/-- Homogeneous additive maps commute with projection. -/
lemma map_proj (h' : B.Graded) (f : A →+ B) (σ : ℤ → ℤ)
    (hinj : Function.Injective σ)
    (hm : ∀ i x, x ∈ A.deg i → f x ∈ B.deg (σ i)) (i : ℤ) (x : A) :
    f (h.proj i x) = h'.proj (σ i) (f x) := by
  induction x using h.induction with
  | add _ _ ih ih' => rw [map_add, map_add, ih, ih', map_add f, map_add]
  | mem j x hx =>
    rw [h.proj_single hx, h'.proj_single (hm j x hx)]
    simp only [hinj.eq_iff]
    split
    · rfl
    · exact map_zero _

lemma proj_mul_left {x : A} (hx : x ∈ A.deg i) (j : ℤ) (y : A) :
    h.proj (i+j) (x*y) = x * h.proj j y := by
  let := h.gradedRing
  rw [h.proj_apply, h.proj_apply]
  exact DirectSum.coe_decompose_mul_add_of_left_mem A.deg hx

lemma proj_mul_right {y : A} (hy : y ∈ A.deg j) (i : ℤ) (x : A) :
    h.proj (i+j) (x*y) = h.proj i x * y := by
  let := h.gradedRing
  rw [h.proj_apply, h.proj_apply]
  exact DirectSum.coe_decompose_mul_add_of_right_mem A.deg hy

lemma proj_smul (r : A.deg0) (i : ℤ) (x : A) :
    h.proj i (r • x) = r • h.proj i x := by
  simpa only [zero_add, A.deg0_smul] using h.proj_mul_left r.property i x

lemma proj_mul_sum (k : ℤ) (x y : A) :
    h.proj k (x * y) = ∑ i ∈ h.support x, h.proj i x * h.proj (k-i) y := by
  conv_lhs => rw [← h.sum_support x, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa using h.proj_mul_left (h.proj_mem i x) (k-i) y

lemma sign_proj (i : ℤ) (x : A) :
    A.sign (h.proj i x) = h.proj i (A.sign x) :=
  h.map_proj h A.sign.toAddMonoidHom id Function.injective_id
    (fun _ _ => A.sign_mem) i x

end Graded

lemma Hom.map_proj (φ : Hom A B) (h : A.Graded) (h' : B.Graded) (i : ℤ) (x : A) :
    φ.f (h.proj i x) = h'.proj i (φ.f x) :=
  h.map_proj h' φ.f.toAddMonoidHom _root_.id Function.injective_id
    (fun _ _ => φ.map_mem) i x

/-! ## Detecting a grading and testing it downstairs -/

/-- It suffices to have spanning and additive projections with the
expected behavior on single degrees. -/
lemma graded_of_projection
    (hspan : ∀ G : AddSubgroup A, (∀ i, A.deg i ≤ G) → G = ⊤)
    (p : ℤ → A →+ A)
    (hp : ∀ i x, x ∈ A.deg i → ∀ j, p j x = if i = j then x else 0) :
    A.Graded := by
  let f := DirectSum.coeAddMonoidHom A.deg
  show Function.Bijective f
  constructor
  · have H (s) (j : ℤ) : p j (f s) = (s j : A) := by
      induction s using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero]; rfl
      | of i x =>
        unfold f
        rw [DirectSum.coeAddMonoidHom_of, hp _ _ x.property]
        by_cases e : i = j
        · subst i; rw [ite_eq_left rfl, DirectSum.of_eq_same]
        · rw [ite_eq_right e, DirectSum.of_eq_of_ne _ _ _ (Ne.symm e)]
          rfl
      | add _ _ ih ih' => rw [map_add, map_add, ih, ih']; rfl
    intro s t e
    refine DFinsupp.ext fun j => Subtype.ext ?_
    rw [← H, ← H, e]
  · exact f.range_eq_top.mp (hspan _ fun i x hx =>
      ⟨_, DirectSum.coeAddMonoidHom_of A.deg i ⟨x, hx⟩⟩)

/-- Descent of grading through a surjection, precisely when its
kernel is homogeneous. -/
lemma Hom.graded_iff (φ : Hom A B) (hs : φ.Onto) (h : A.Graded) :
    B.Graded ↔ ∀ x, φ.f x = 0 → ∀ i, φ.f (h.proj i x) = 0 := by
  constructor
  · intro h' x hx i
    rw [φ.map_proj h h', hx, map_zero]
  intro hk
  let f := φ.f.toAddMonoidHom
  let g (i) : {g : A →+ B // f.ker ≤ g.ker} := ⟨f.comp (h.proj i), fun x hx => hk x hx i⟩
  let p i := f.liftOfSurjective hs.surjective (g i)
  have pe (i) (x) : p i (φ.f x) = φ.f (h.proj i x) :=
    f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hs.surjective) (g i) x
  refine graded_of_projection ?_ p ?_
  · intro G hG
    apply top_unique
    rintro y -
    obtain ⟨x, rfl⟩ := hs.surjective y
    induction x using h.induction with
    | mem i x hx => exact hG i (φ.map_mem hx)
    | add _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  · intro i y hy j
    obtain ⟨x, hx, rfl⟩ := hs.lifts hy
    rw [pe, h.proj_single hx]
    split
    · rfl
    · exact map_zero _

/-! ## Stupid filtration -/

section
variable (A)

/-- Subgroup spanned by degrees ≥ i. -/
def stupid (i : ℤ) : AddSubgroup A :=
  ⨆ j : Set.Ici i, A.deg j

lemma deg_le_stupid (h : i ≤ j) : A.deg j ≤ A.stupid i :=
  le_iSup (fun t : Set.Ici i => A.deg t) ⟨j, h⟩

lemma stupid_le {G : AddSubgroup A} :
    A.stupid i ≤ G ↔ ∀ j, i ≤ j → A.deg j ≤ G := by
  rw [stupid, iSup_le_iff, Subtype.forall]
  rfl

lemma stupid_anti : Antitone A.stupid := fun _ _ e =>
  A.stupid_le.mpr fun _ hj => A.deg_le_stupid (e.trans hj)

@[elab_as_elim] lemma stupid_induction {p : A → Prop} {x : A} (hx : x ∈ A.stupid i)
    (mem : ∀ j, i ≤ j → ∀ x, x ∈ A.deg j → p x)
    (add : ∀ x y, p x → p y → p (x+y)) : p x :=
  AddSubgroup.iSup_induction _ (C := p) hx
    (fun j => mem _ j.property) (mem _ le_rfl _ (zero_mem _)) add

lemma stupid_mul {x y} (hx : x ∈ A.stupid i) (hy : y ∈ A.stupid j) :
    x * y ∈ A.stupid (i+j) := by
  refine A.stupid_induction hx ?_ (by
    intro _ _ ih ih'; rw [add_mul]; exact add_mem ih ih')
  intro i' hi x hx
  refine A.stupid_induction hy ?_ (by
    intro _ _ ih ih'; rw [mul_add]; exact add_mem ih ih')
  intro j' hj y hy
  exact A.deg_le_stupid (add_le_add hi hj) (A.mul_mem hx hy)

lemma stupid_sign {x} (hx : x ∈ A.stupid i) : A.sign x ∈ A.stupid i :=
  A.stupid_induction hx
    (fun _ hj _ hx => A.deg_le_stupid hj (A.sign_mem hx))
    (by intro _ _ ih ih'; rw [map_add]; exact add_mem ih ih')

end

lemma Hom.map_stupid (φ : Hom A B) {x} (hx : x ∈ A.stupid i) :
    φ.f x ∈ B.stupid i :=
  A.stupid_induction hx
    (fun _ hj _ hx => B.deg_le_stupid hj (φ.map_mem hx))
    (by intro _ _ ih ih'; rw [map_add]; exact add_mem ih ih')

namespace Graded
variable (h : A.Graded)

lemma stupid_proj {x} (hx : x ∈ A.stupid i) (hj : j < i) : h.proj j x = 0 :=
  A.stupid_induction hx
    (fun _ hk _ hx => h.proj_ne hx (hj.trans_le hk).ne')
    (by intro _ _ ih ih'; rw [map_add, ih, ih', add_zero])

lemma stupid_iff {x} :
    x ∈ A.stupid i ↔ ∀ j, j < i → h.proj j x = 0 := by
  refine ⟨fun hx _ => h.stupid_proj hx, fun hx => h.mem_of_proj_mem fun j => ?_⟩
  rcases le_or_gt i j with e | e
  · exact A.deg_le_stupid e (h.proj_mem j x)
  · rw [hx j e]; exact zero_mem _

include h in
lemma stupid_piece {x} (hx : x ∈ A.deg j) :
    x ∈ A.stupid i ↔ i ≤ j ∨ x = 0 := by
  constructor
  · intro k
    rcases le_or_gt i j with e | e
    · exact Or.inl e
    · exact Or.inr ((h.proj_of_mem hx).symm.trans (h.stupid_proj k e))
  · rintro (e | rfl)
    · exact A.deg_le_stupid e hx
    · exact zero_mem _

lemma sub_proj_std {x} (hx : x ∈ A.stupid i) : x - h.proj i x ∈ A.stupid (i+1) := by
  apply h.stupid_iff.mpr
  intro j hj
  rw [map_sub]
  rcases (show j ≤ i by omega).eq_or_lt with rfl | lt
  · rw [proj_proj, sub_self]
  · rw [h.proj_ne (h.proj_mem i x) lt.ne', h.stupid_proj hx lt, sub_self]

variable (n : A.Nonneg)

include n

lemma proj_neg (hi : i < 0) (x : A) : h.proj i x = 0 :=
  (show h.proj i x ∈ (⊥ : AddSubgroup A) by rw [← n i hi]; exact h.proj_mem i x)

include h in
lemma stupid_zero : A.stupid 0 = ⊤ :=
  top_unique (fun x _ => h.stupid_iff.mpr fun _ hi => h.proj_neg n hi x)

include h in
lemma mem_stupid_zero (x : A) : x ∈ A.stupid 0 := by rw [h.stupid_zero n]; trivial

lemma proj_mul_zero (x y : A) :
    h.proj 0 (x*y) = h.proj 0 x * h.proj 0 y := by
  have u := h.sub_proj_std (h.mem_stupid_zero n x)
  have v := h.stupid_proj (A.stupid_mul u (h.mem_stupid_zero n y))
    (j := 0) (by decide)
  rw [sub_mul, map_sub, sub_eq_zero] at v
  exact v.trans (h.proj_mul_left (h.proj_mem _ _) 0 y)

/-- Projection to degree zero as a ring map in nonnegative grading. -/
def head : A →+* A.deg0 :=
  A.toDeg0
    { h.proj 0 with
      map_one' := h.proj_of_mem A.one_mem
      map_mul' := h.proj_mul_zero n }
    (h.proj_mem 0)

@[simp] lemma coe_head (x : A) : (h.head n x : A) = h.proj 0 x := by
  unfold head; rw [coe_toDeg0]; rfl

@[simp] lemma head_deg0 (x : A.deg0) : h.head n x = x :=
  Piece.ext (by simp)

end Graded

end
end GA

namespace CDGA

public section

variable {A : CDGA} {i : ℤ}

lemma d_proj (A : CDGA) (h : A.Graded) (i : ℤ) (x : A) :
    A.d (h.proj i x) = h.proj (i+1) (A.d x) :=
  h.map_proj h A.d (· + 1) (add_left_injective 1) (fun _ _ => A.d_mem) i x

lemma stupid_d_succ {x} (hx : x ∈ A.stupid i) :
    A.d x ∈ A.stupid (i+1) :=
  A.stupid_induction hx
    (fun _ e _ hx => A.deg_le_stupid (by gcongr) (A.d_mem hx))
    (by intro _ _ ih ih'; rw [map_add]; exact add_mem ih ih')

lemma stupid_d {x} (hx : x ∈ A.stupid i) : A.d x ∈ A.stupid i :=
  A.stupid_anti (by omega) (stupid_d_succ hx)

/-- Stupid filtration on a nonnegatively graded CDGA. -/
@[expose] def stupidIdeal (A : CDGA) (h : A.Graded) (n : A.Nonneg) (i : ℤ) : A.DGIdeal where
  toAddSubgroup := A.stupid i
  mul_mem_left' a _ hx := by
    have := A.stupid_mul (h.mem_stupid_zero n a) hx
    rw [zero_add] at this
    exact this
  mul_mem_right' a _ hx := by
    have := A.stupid_mul hx (h.mem_stupid_zero n a)
    rw [add_zero] at this
    exact this
  sign_mem' := A.stupid_sign
  d_mem' := stupid_d

@[simp] lemma mem_stupidIdeal (h : A.Graded) (n : A.Nonneg) {x : A} :
    x ∈ A.stupidIdeal h n i ↔ x ∈ A.stupid i := Iff.rfl

lemma stupidIdeal_piece (A : CDGA) (h : A.Graded) (n : A.Nonneg) (i j : ℤ) :
    (A.stupidIdeal h n i).piece j = if i ≤ j then ⊤ else ⊥ := by
  ext x
  rw [DGIdeal.mem_piece, mem_stupidIdeal, h.stupid_piece x.property]
  split <;> simp [*]

namespace DGIdeal

/-- Homogeneous dg ideal. -/
@[expose] def Homogeneous (I : A.DGIdeal) (h : A.Graded) : Prop :=
  ∀ ⦃x⦄, x ∈ I → ∀ i, h.proj i x ∈ I

lemma homogeneous_iff (I : A.DGIdeal) (h : A.Graded) :
    letI := h.gradedRing
    I.Homogeneous h ↔ DirectSum.SetLike.IsHomogeneous A.deg I := by
  let := h.gradedRing
  constructor
  · intro t i x hx
    rw [← h.proj_apply]
    exact t hx i
  · intro t x hx i
    rw [h.proj_apply]
    exact t i hx

lemma homogeneous_stupid (A : CDGA) (h : A.Graded) (n : A.Nonneg) (i : ℤ) :
    (A.stupidIdeal h n i).Homogeneous h := by
  intro x hx j
  rw [mem_stupidIdeal] at hx ⊢
  rw [h.stupid_piece (h.proj_mem j x)]
  rcases le_or_gt i j with e | e
  · exact Or.inl e
  · exact Or.inr (h.stupid_proj hx e)

lemma quot_graded_iff (I : A.DGIdeal) (h : A.Graded) :
    I.quot.Graded ↔ I.Homogeneous h := by
  rw [I.π.toGA.graded_iff I.π_onto h]
  simp only [π_zero]
  rfl

namespace Homogeneous

variable {I J : A.DGIdeal} {h : A.Graded}

lemma quot_graded (t : I.Homogeneous h) : I.quot.Graded :=
  (I.quot_graded_iff h).mpr t

lemma mem (t : I.Homogeneous h) {x} : x ∈ I ↔ ∀ i, h.proj i x ∈ I :=
  ⟨fun hx => t hx, h.mem_of_proj_mem⟩

lemma le (t : I.Homogeneous h)
    (m : ∀ i x, x ∈ I → x ∈ A.deg i → x ∈ J) :
    I ≤ J :=
  fun _ hx => h.mem_of_proj_mem fun i => m i _ (t hx i) (h.proj_mem i _)

end Homogeneous

section

variable (h : A.Graded) (G : ℤ → AddSubgroup A)
  (mg : ∀ i j x y, x ∈ A.deg i → y ∈ A.deg j → y ∈ G j → x*y ∈ G (i+j))
  (dg : ∀ i x, x ∈ A.deg i → x ∈ G i → A.d x ∈ G (i+1))

/-- Ideal with componentwise membership. -/
def ofPieces : A.DGIdeal where
  carrier := {x | ∀ i, h.proj i x ∈ G i}
  zero_mem' := by simp
  add_mem' := by
    rintro x y hx hy i
    rw [map_add]
    exact add_mem (hx i) (hy i)
  neg_mem' := by
    rintro x hx i
    rw [map_neg]; exact neg_mem (hx i)
  sign_mem' := by
    rintro x hx i
    rw [← h.sign_proj, A.sign_piece (h.proj_mem i x)]
    split
    · exact neg_mem (hx i)
    · exact hx i
  d_mem' := by
    rintro x hx j
    obtain ⟨i, rfl⟩ := (add_right_surjective (1 : ℤ)) j
    rw [← A.d_proj]
    exact dg i _ (h.proj_mem i x) (hx i)
  mul_mem_left' := by
    rintro x y hy k
    rw [h.proj_mul_sum]
    refine sum_mem fun i _ => ?_
    simpa using mg i (k-i) _ _ (h.proj_mem i x) (h.proj_mem _ y) (hy _)
  mul_mem_right' := by
    rintro y x hx k
    rw [h.proj_mul_sum]
    refine sum_mem fun i _ => ?_
    rw [A.comm_piece (h.proj_mem i x) (h.proj_mem (k-i) y)]
    have m := mg (k-i) i _ _ (h.proj_mem _ y) (h.proj_mem i x) (hx i)
    rw [sub_add_cancel] at m
    split
    · exact neg_mem m
    · exact m

lemma mem_ofPieces {x} :
    x ∈ ofPieces h G mg dg ↔ ∀ i, h.proj i x ∈ G i := by
  unfold ofPieces
  rfl

lemma mem_ofPieces_single {x} (hx : x ∈ A.deg i) :
    x ∈ ofPieces h G mg dg ↔ x ∈ G i := by
  rw [mem_ofPieces]
  constructor
  · intro t
    rw [← h.proj_of_mem hx]
    exact t i
  · intro t j
    rw [h.proj_single hx]
    split
    · subst j; exact t
    · exact zero_mem _

lemma homogeneous_ofPieces : (ofPieces h G mg dg).Homogeneous h := by
  intro x hx i
  rw [mem_ofPieces_single h G mg dg (h.proj_mem i x)]
  exact (mem_ofPieces h G mg dg).mp hx i

end

/-- Largest homogeneous ideal contained in a given ideal. -/
def homogeneousCore (h : A.Graded) (I : A.DGIdeal) : A.DGIdeal :=
  ofPieces h (fun _ => I.toAddSubgroup) (fun _ _ x _ _ _ => I.mul_mem_left x)
    (fun _ _ _ => I.d_mem)

lemma mem_homogeneousCore (h : A.Graded) (I : A.DGIdeal) {x} :
    x ∈ homogeneousCore h I ↔ ∀ i, h.proj i x ∈ I :=
  mem_ofPieces ..

lemma homogeneousCore_le (h : A.Graded) (I : A.DGIdeal) :
    homogeneousCore h I ≤ I :=
  fun _ hx => h.mem_of_proj_mem ((mem_homogeneousCore h I).mp hx)

variable {I J : A.DGIdeal} {h : A.Graded}

lemma homogeneousCore_homogeneous :
    (homogeneousCore h I).Homogeneous h := homogeneous_ofPieces ..

lemma Homogeneous.le_core (t : I.Homogeneous h) (e : I ≤ J) :
    I ≤ homogeneousCore h J :=
  fun _ hx => (mem_homogeneousCore h J).mpr fun i => e (t hx i)

lemma homogeneous_of_le (e : I ≤ homogeneousCore h I) : I.Homogeneous h :=
  fun _ hx => (mem_homogeneousCore h I).mp (e hx)

lemma homogeneous_span {s : Set A}
    (m : ∀ x ∈ s, ∀ i, h.proj i x ∈ span s) : (span s).Homogeneous h :=
  homogeneous_of_le (span_le.mpr (fun _ hx => (mem_homogeneousCore h _).mpr (m _ hx)))

lemma homogeneous_span_of_single (h : A.Graded) {s : Set A}
    (m : ∀ x ∈ s, ∃ i, x ∈ A.deg i) : (span s).Homogeneous h := by
  apply homogeneous_span
  intro x hx j
  obtain ⟨i, hi⟩ := m x hx
  rw [h.proj_single hi]
  split
  · exact subset_span hx
  · exact zero_mem _

lemma homogeneous_iSup {ι : Sort*} {F : ι → A.DGIdeal}
    (t : ∀ i, (F i).Homogeneous h) : (iSup F).Homogeneous h :=
  homogeneous_of_le (iSup_le fun i => (t i).le_core (le_iSup F i))

lemma Homogeneous.sup (t : I.Homogeneous h) (u : J.Homogeneous h) :
    (I ⊔ J).Homogeneous h :=
  homogeneous_of_le (sup_le (t.le_core le_sup_left) (u.le_core le_sup_right))

lemma Homogeneous.comap {B : CDGA} {h' : B.Graded} {K : B.DGIdeal}
    (t : K.Homogeneous h') (h : A.Graded) (φ : A.Hom B) :
    (K.comap φ).Homogeneous h := by
  intro x hx i
  rw [mem_comap, φ.map_proj h h']
  exact t (mem_comap.mp hx) i

lemma Homogeneous.map {B : CDGA}
    (t : I.Homogeneous h) (h' : B.Graded) (φ : A.Hom B) :
    (I.map φ).Homogeneous h' := by
  apply homogeneous_of_le
  apply map_le.mpr
  intro x hx
  rw [mem_comap, mem_homogeneousCore]
  intro i
  rw [← φ.map_proj h h']
  exact mem_map_of_mem φ (t hx i)

lemma Homogeneous.mem_map {B : CDGA}
    (t : I.Homogeneous h) (h' : B.Graded) (φ : A.Hom B) (hs : Function.Surjective φ.f)
    {y : B} (hy : y ∈ B.deg i) :
    y ∈ I.map φ ↔ ∃ x ∈ I, x ∈ A.deg i ∧ φ.f x = y := by
  rw [map_surjective_mem hs]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, t hx i, h.proj_mem i x, ?_⟩
    rw [φ.map_proj h h', h'.proj_of_mem hy]
  · rintro ⟨x, hx, _, rfl⟩; exact ⟨x, hx, rfl⟩

end DGIdeal
end
end CDGA

public section
namespace GA

/-! ## Maps and components -/

namespace Hom
variable {A B : GA}

lemma injective_iff_components (φ : Hom A B) (h : A.Graded) (h' : B.Graded) :
    Function.Injective φ.f ↔ ∀ i, Function.Injective (φ.component i) := by
  refine ⟨component_injective, fun t x y e => h.ext fun i => ?_⟩
  have H : (⟨_, h.proj_mem i x⟩ : A.Piece i) = ⟨_, h.proj_mem i y⟩ := by
    refine t i (Piece.ext ?_)
    show φ.f (h.proj i x) = φ.f (h.proj i y)
    rw [φ.map_proj h h', φ.map_proj h h', e]
  exact congrArg Piece.val H

lemma onto_of_surjective (φ : Hom A B) (h : A.Graded) (h' : B.Graded)
    (t : Function.Surjective φ.f) : φ.Onto where
  surjective := t
  lifts {i y} hy := by
    obtain ⟨x, rfl⟩ := t y
    exact ⟨_, h.proj_mem i x, by rw [φ.map_proj h h', h'.proj_of_mem hy]⟩

lemma embeds_of_injective (φ : Hom A B) (h : A.Graded) (h' : B.Graded)
    (t : Function.Injective φ.f) : φ.Embeds where
  injective := t
  mem {i x} hx :=
    have e : h.proj i x = x := t (by rw [φ.map_proj h h', h'.proj_of_mem hx])
    e ▸ h.proj_mem i x

lemma onto_iff_components (φ : Hom A B) (h' : B.Graded) :
    φ.Onto ↔ ∀ i, Function.Surjective (φ.component i) := by
  refine ⟨Onto.component_surjective, fun t => ?_⟩
  have l {i} {y} (hy : y ∈ B.deg i) : ∃ x ∈ A.deg i, φ.f x = y := by
    obtain ⟨x, hx⟩ := t i ⟨y, hy⟩
    exact ⟨_, x.property, congrArg Piece.val hx⟩
  refine ⟨fun y => ?_, l⟩
  induction y using h'.induction with
  | mem i y hy =>
    obtain ⟨x, _, rfl⟩ := l hy; exact ⟨x, rfl⟩
  | add _ _ ih ih' =>
    obtain ⟨x, rfl⟩ := ih
    obtain ⟨x', rfl⟩ := ih'
    exact ⟨_, map_add φ.f x x'⟩

lemma bijective_iff_components (φ : Hom A B) (h : A.Graded) (h' : B.Graded) :
    φ.Bijective ↔ ∀ i, Function.Bijective (φ.component i) :=
  ⟨Bijective.component_bijective, fun t =>
    ⟨(φ.onto_iff_components h').mpr (fun i => (t i).2),
     (φ.injective_iff_components h h').mpr (fun i => (t i).1)⟩⟩

end Hom
end GA
end
end OAI.NumberTheory.Transcendence
