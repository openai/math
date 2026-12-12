module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.Star.Pi

/-! # Blocks of a coordinate space

An API for the direct sum of a tuple of cohomology spaces (in
coordinates). We often want to talk about unions of blocks, cut
spaces, actions and operators, referring to the same global coordinate
space throughout.

The two types are ι (coordinate indices) and I (component/block
indices). See `Blocks.sigma` for the sigma-type case.

* `scale c` for the action by tuples
* `cut b` and `atBlock i` for projection, `Supported b` predicate
* `join` for choosing the i-th part from the i-th vector
* `Aligned` predicate of block diagonal matrices
* `weave` for the block diagonal matrix from a tuple of matrices
-/

@[expose] public section
noncomputable section

open Matrix Classical

namespace OAI.NumberTheory.Transcendence.Arcs

variable {ι I R : Type*}

@[ext] structure Blocks (ι I : Type*) where
  part : ι → I

namespace Blocks
variable (S : Blocks ι I)

def sigma (k : I → Type*) : Blocks ((i : I) × k i) I where
  part := Sigma.fst

@[simp] theorem part_sigma (k : I → Type*) : (sigma k).part = Sigma.fst := rfl

def Supported [Zero R] (b : Set I) (x : ι → R) : Prop :=
  ∀ j, S.part j ∉ b → x j = 0

def Aligned [Zero R] (A : Matrix ι ι R) : Prop :=
  ∀ j k, S.part j ≠ S.part k → A j k = 0

variable [CommRing R]

def scale : (I → R) →ₐ[R] Module.End R (ι → R) where
  toFun c := {
    toFun x j := c (S.part j) * x j
    map_add' _ _ := funext fun _ => mul_add ..
    map_smul' _ _ := funext fun _ => mul_left_comm .. }
  map_zero' := LinearMap.ext fun _ => funext fun _ => zero_mul _
  map_one' := LinearMap.ext fun _ => funext fun _ => one_mul _
  map_add' _ _ := LinearMap.ext fun _ => funext fun _ => add_mul ..
  map_mul' _ _ := LinearMap.ext fun _ => funext fun _ => mul_assoc ..
  commutes' r := LinearMap.ext fun x => funext fun j => by
    change algebraMap R (I → R) r (S.part j) * x j = r * x j
    simp

theorem scale_apply (c : I → R) (x : ι → R) (j : ι) :
    S.scale c x j = c (S.part j) * x j := rfl

theorem scale_scale (c d : I → R) (x : ι → R) :
    S.scale c (S.scale d x) = S.scale (c * d) x := by
  rw [map_mul]; rfl

theorem scale_comm (c d : I → R) (x : ι → R) :
    S.scale c (S.scale d x) = S.scale d (S.scale c x) := by
  rw [scale_scale, scale_scale, mul_comm]

@[simp] theorem scale_const (r : R) (x : ι → R) :
    S.scale (fun _ => r) x = r • x := rfl

def cut (b : Set I) : Module.End R (ι → R) :=
  S.scale (b.indicator 1)

/-- Singleton cut. -/
abbrev atBlock (i : I) : Module.End R (ι → R) :=
  S.cut {i}

theorem cut_apply (b : Set I) (x : ι → R) (j : ι) :
    S.cut b x j = if S.part j ∈ b then x j else 0 := by
  by_cases h : S.part j ∈ b <;> simp [cut, scale_apply, h]

theorem atBlock_apply (i : I) (x : ι → R) (j : ι) :
    S.atBlock i x j = if S.part j = i then x j else 0 := by
  simp [atBlock, cut_apply]

@[simp] theorem cut_apply_mem (b : Set I) (x : ι → R) (j : ι) (h : S.part j ∈ b) :
    S.cut b x j = x j := by simp [cut_apply, h]

@[simp] theorem cut_apply_notMem (b : Set I) (x : ι → R) (j : ι) (h : S.part j ∉ b) :
    S.cut b x j = 0 := by simp [cut_apply, h]

@[simp] theorem atBlock_apply_self (x : ι → R) (j : ι) : S.atBlock (S.part j) x j = x j :=
  cut_apply_mem S _ _ _ (Set.mem_singleton _)

theorem ext_atBlock {x y : ι → R} (h : ∀ i, S.atBlock i x = S.atBlock i y) :
    x = y := by
  ext j
  rw [← S.atBlock_apply_self x, ← S.atBlock_apply_self y, h]

@[simp] theorem supported_cut (b : Set I) (x : ι → R) : S.Supported b (S.cut b x) :=
  S.cut_apply_notMem b x

@[simp] theorem supported_atBlock (i : I) (x : ι → R) : S.Supported {i} (S.atBlock i x) :=
  S.supported_cut _ _

@[simp] theorem cut_empty (x : ι → R) : S.cut ∅ x = 0 := by ext; simp
@[simp] theorem cut_univ (x : ι → R) : S.cut Set.univ x = x := by ext; simp

@[simp] theorem cut_cut (b d : Set I) (x : ι → R) :
    S.cut b (S.cut d x) = S.cut (b ∩ d) x := by
  ext; simp [cut_apply, ite_and]

theorem cut_comm (b d : Set I) (x : ι → R) :
    S.cut b (S.cut d x) = S.cut d (S.cut b x) := by
  rw [cut_cut, cut_cut, Set.inter_comm]

theorem cut_add_compl (b : Set I) (x : ι → R) :
    S.cut b x + S.cut bᶜ x = x := by
  ext j
  by_cases h : S.part j ∈ b <;> simp [h]

theorem cut_compl (b : Set I) (x : ι → R) :
    S.cut bᶜ x = x - S.cut b x :=
  eq_sub_of_add_eq' (cut_add_compl ..)

theorem cut_scale (b : Set I) (c : I → R) (x : ι → R) :
    S.cut b (S.scale c x) = S.scale c (S.cut b x) :=
  S.scale_comm ..

def space (b : Set I) : Submodule R (ι → R) where
  carrier := {x | S.Supported b x}
  zero_mem' _ _ := rfl
  add_mem' x y j h := by rw [Pi.add_apply, x j h, y j h, add_zero]
  smul_mem' r _ x j h := by rw [Pi.smul_apply, x j h, smul_zero]

variable {S} {b d : Set I} {i : I} {x y : ι → R}

@[simp] theorem mem_space : x ∈ S.space b ↔ S.Supported b x := Iff.rfl

namespace Supported

@[simp] theorem zero : S.Supported b (0 : ι → R) := (S.space (R := R) b).zero_mem
protected theorem add : S.Supported b x → S.Supported b y → S.Supported b (x+y) :=
  (S.space (R := R) b).add_mem
protected theorem sub : S.Supported b x → S.Supported b y → S.Supported b (x-y) :=
  (S.space (R := R) b).sub_mem
protected theorem neg : S.Supported b x → S.Supported b (-x) :=
  (S.space (R := R) b).neg_mem
protected theorem smul (h : S.Supported b x) (r : R) : S.Supported b (r • x) :=
  (S.space (R := R) b).smul_mem r h

protected theorem scale (h : S.Supported b x) (c : I → R) : S.Supported b (S.scale c x) :=
  fun j hj => by rw [scale_apply, h j hj, mul_zero]

protected theorem cut (h : S.Supported b x) (d : Set I) : S.Supported b (S.cut d x) :=
  h.scale _

theorem mono (h : S.Supported b x) (hd : b ⊆ d) : S.Supported d x :=
  fun j hj => h j fun hj' => hj (hd hj')

theorem scale_congr (h : S.Supported b x) {c f : I → R} (e : b.EqOn c f) :
    S.scale c x = S.scale f x := by
  ext j
  rw [scale_apply, scale_apply]
  by_cases hj : S.part j ∈ b
  · rw [e hj]
  · rw [h _ hj, mul_zero, mul_zero]

theorem scale_singleton (h : S.Supported {i} x) (c : I → R) :
    S.scale c x = c i • x :=
  h.scale_congr (f := fun _ => c i) (fun _ h => congrArg c h)

theorem cut_eq (h : S.Supported b x) : S.cut b x = x := by
  ext j
  by_cases hj : S.part j ∈ b
  · exact cut_apply_mem S _ _ _ hj
  · rw [cut_apply_notMem _ _ _ _ hj, h j hj]

theorem cut_zero (h : S.Supported b x) (e : Disjoint b d) : S.cut d x = 0 := by
  rw [← h.cut_eq, cut_cut, Set.disjoint_iff_inter_eq_empty.mp e.symm, cut_empty]

theorem atBlock_zero (h : S.Supported b x) (hi : i ∉ b) : S.atBlock i x = 0 :=
  h.cut_zero (Set.disjoint_singleton_right.mpr hi)

end Supported

theorem supported_iff : S.Supported b x ↔ S.cut b x = x :=
  ⟨Supported.cut_eq, fun e => e ▸ supported_cut S b x⟩

theorem cut_eq_iff :
    S.cut b x = S.cut b y ↔ ∀ j, S.part j ∈ b → x j = y j := by
  refine ⟨fun h j hj => by simpa [hj] using congrFun h j, ?_⟩
  intro h
  ext j
  by_cases hj : S.part j ∈ b <;> simp [hj, h]

variable (S)

@[simp] theorem scale_atBlock (i : I) (c : I → R) (x : ι → R) :
    S.scale c (S.atBlock i x) = c i • S.atBlock i x :=
  (S.supported_atBlock i x).scale_singleton _

@[simp] theorem atBlock_scale (i : I) (c : I → R) (x : ι → R) :
    S.atBlock i (S.scale c x) = c i • S.atBlock i x :=
  (S.cut_scale _ _ _).trans (S.scale_atBlock ..)

theorem atBlock_cut (i : I) (b : Set I) (x : ι → R) :
    S.atBlock i (S.cut b x) = if i ∈ b then S.atBlock i x else 0 := by
  rw [cut, atBlock_scale]
  by_cases h : i ∈ b <;> simp [h]

@[simp] theorem atBlock_atBlock (i j : I) (x : ι → R) :
    S.atBlock i (S.atBlock j x) = if i = j then S.atBlock i x else 0 := by
  rw [show S.atBlock j x = S.cut {j} x from rfl, atBlock_cut]
  simp

def join : (I → ι → R) →ₗ[R] (ι → R) where
  toFun f j := f (S.part j) j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem join_apply (f : I → ι → R) (j : ι) :
    S.join f j = f (S.part j) j := rfl

@[simp] theorem join_const (x : ι → R) : S.join (fun _ => x) = x := rfl

@[simp] theorem atBlock_join (f : I → ι → R) (i : I) :
    S.atBlock i (S.join f) = S.atBlock i (f i) :=
  cut_eq_iff.mpr fun j (h : S.part j = i) => by rw [join_apply, h]

theorem sum_atBlock_join [Fintype I] (f : I → ι → R) :
    ∑ i, S.atBlock i (f i) = S.join f := by
  ext j; simp [Finset.sum_apply, atBlock_apply, join_apply]

theorem sum_atBlock [Fintype I] (x : ι → R) :
    ∑ i, S.atBlock i x = x :=
  S.sum_atBlock_join (fun _ => x)

theorem scale_eq_sum [Fintype I] (c : I → R) (x : ι → R) :
    S.scale c x = ∑ i, c i • S.atBlock i x := by
  simpa only [atBlock_scale] using (S.sum_atBlock (S.scale c x)).symm

theorem cut_eq_sum (t : Finset I) (x : ι → R) :
    S.cut t x = ∑ i ∈ t, S.atBlock i x := by
  ext j; simp [Finset.sum_apply, cut_apply]

@[simp] theorem join_atBlock (x : ι → R) : S.join (fun i => S.atBlock i x) = x :=
  funext fun j => S.atBlock_apply_self x j

variable {S}

section matrix
variable {A B : Matrix ι ι R}

def weave (S : Blocks ι I) : (I → Matrix ι ι R) →ₗ[R] Matrix ι ι R where
  toFun F := of fun j k => if S.part j = S.part k then F (S.part j) j k else 0
  map_add' F G := by ext; simp [ite_add_ite]
  map_smul' c F := by ext; simp

theorem weave_apply (S : Blocks ι I) (F : I → Matrix ι ι R) (j k : ι) :
    S.weave F j k = if S.part j = S.part k then F (S.part j) j k else 0 := rfl

theorem aligned_weave (S : Blocks ι I) (F : I → Matrix ι ι R) :
    S.Aligned (S.weave F) :=
  fun _ _ h => ite_eq_right h

namespace Aligned

theorem weave_const (a : S.Aligned A) : S.weave (fun _ => A) = A := by
  ext j k
  rw [weave_apply]
  split
  · rfl
  · exact (a _ _ ‹_›).symm

protected theorem zero : S.Aligned (0 : Matrix ι ι R) := fun _ _ _ => rfl

protected theorem add (a : S.Aligned A) (b : S.Aligned B) : S.Aligned (A+B) :=
  fun _ _ h => by rw [add_apply, a _ _ h, b _ _ h, add_zero]

protected theorem smul (a : S.Aligned A) (c : R) : S.Aligned (c • A) :=
  fun _ _ h => by rw [smul_apply, a _ _ h, smul_zero]

protected theorem neg (a : S.Aligned A) : S.Aligned (-A) :=
  fun _ _ h => by rw [neg_apply, a _ _ h, neg_zero]

protected theorem sub (a : S.Aligned A) (b : S.Aligned B) : S.Aligned (A-B) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

protected theorem map {T : Type*} [Zero T] (a : S.Aligned A) (f : R → T) (h : f 0 = 0) :
    S.Aligned (A.map f) :=
  fun _ _ k => by rw [map_apply, a _ _ k, h]

protected theorem transpose (a : S.Aligned A) : S.Aligned Aᵀ :=
  fun _ _ k => a _ _ k.symm

protected theorem diagonal [DecidableEq ι] (x : ι → R) : S.Aligned (diagonal x) :=
  fun _ _ k => diagonal_apply_ne _ (ne_of_apply_ne _ k)

protected theorem one [DecidableEq ι] : S.Aligned (1 : Matrix ι ι R) :=
  .diagonal _

end Aligned

section
variable (S) [DecidableEq ι]

def scaleMatrix (c : I → R) : Matrix ι ι R :=
  diagonal (c ∘ S.part)

theorem aligned_scaleMatrix (c : I → R) : S.Aligned (S.scaleMatrix c) :=
  .diagonal _

def cutMatrix (b : Set I) : Matrix ι ι R :=
  S.scaleMatrix (b.indicator 1)

abbrev atMatrix (i : I) : Matrix ι ι R :=
  S.cutMatrix {i}

variable [Fintype ι]

@[simp] theorem scaleMatrix_mulVec (c : I → R) (x : ι → R) :
    S.scaleMatrix c *ᵥ x = S.scale c x :=
  funext (mulVec_diagonal _ x)

@[simp] theorem cutMatrix_mulVec (b : Set I) (x : ι → R) :
    S.cutMatrix b *ᵥ x = S.cut b x :=
  S.scaleMatrix_mulVec ..

@[simp] theorem scaleMatrix_mul (c : I → R) (A : Matrix ι ι R) (j k : ι) :
    (S.scaleMatrix c * A) j k = c (S.part j) * A j k :=
  diagonal_mul ..

@[simp] theorem mul_scaleMatrix (c : I → R) (A : Matrix ι ι R) (j k : ι) :
    (A * S.scaleMatrix c) j k = A j k * c (S.part k) :=
  mul_diagonal ..

end

variable [Fintype ι]

namespace Aligned

theorem commute_scaleMatrix [DecidableEq ι] (a : S.Aligned A) (c : I → R) :
    Commute (S.scaleMatrix c) A := by
  show _ * _ = _
  ext j k
  rw [mul_scaleMatrix, scaleMatrix_mul]
  by_cases h : S.part j = S.part k
  · rw [h, mul_comm]
  · rw [a _ _ h, zero_mul, mul_zero]

theorem commute_cutMatrix [DecidableEq ι] (a : S.Aligned A) (b : Set I) :
    Commute (S.cutMatrix b) A :=
  a.commute_scaleMatrix _

theorem scale_mulVec (a : S.Aligned A) (c : I → R) (x : ι → R) :
    S.scale c (A *ᵥ x) = A *ᵥ S.scale c x := by
  rw [← scaleMatrix_mulVec, ← scaleMatrix_mulVec, mulVec_mulVec,
    mulVec_mulVec, (a.commute_scaleMatrix _).eq]

theorem cut_mulVec (a : S.Aligned A) (b : Set I) (x : ι → R) :
    S.cut b (A *ᵥ x) = A *ᵥ S.cut b x :=
  a.scale_mulVec ..

theorem atBlock_mulVec (a : S.Aligned A) (i : I) (x : ι → R) :
    S.atBlock i (A *ᵥ x) = A *ᵥ S.atBlock i x :=
  a.cut_mulVec ..

theorem supported_mulVec (a : S.Aligned A) (h : S.Supported b x) :
    S.Supported b (A *ᵥ x) :=
  supported_iff.mpr (by rw [a.cut_mulVec, h.cut_eq])

end Aligned

theorem aligned_iff :
    S.Aligned A ↔ ∀ i x, S.atBlock i (A *ᵥ x) = A *ᵥ S.atBlock i x := by
  refine ⟨Aligned.atBlock_mulVec, ?_⟩
  intro h j k hj
  have e : S.atBlock (S.part j) (Pi.single k 1 : ι → R) = 0 := by
    ext l
    by_cases p : l = k <;> simp [atBlock_apply, p, hj.symm]
  have w := congrFun (h (S.part j) (Pi.single k 1)) j
  simpa [e] using w

theorem aligned_iff_commute [DecidableEq ι] :
    S.Aligned A ↔ ∀ i, Commute (S.atMatrix i) A := by
  refine ⟨fun a i => a.commute_cutMatrix _, fun h => aligned_iff.mpr ?_⟩
  intro i v
  simp only [atBlock, ← S.cutMatrix_mulVec, mulVec_mulVec]
  rw [(h i).eq]

protected theorem Aligned.mul (a : S.Aligned A) (b : S.Aligned B) :
    S.Aligned (A * B) := by
  rw [aligned_iff_commute]
  intro i
  exact (a.commute_cutMatrix _).mul_right (b.commute_cutMatrix _)

omit [Fintype ι] in
theorem aligned_weave_eq (F : I → Matrix ι ι R) (a : S.Aligned A)
    (h : ∀ i j k, S.part j = i → S.part k = i → A j k = F i j k) :
    S.weave F = A := by
  ext j k
  rw [weave_apply]
  split
  · exact (h _ _ _ rfl (Eq.symm ‹_›)).symm
  · exact (a _ _ ‹_›).symm

variable (S)

theorem weave_mulVec (F : I → Matrix ι ι R) (x : ι → R) :
    S.weave F *ᵥ x = S.join fun i => F i *ᵥ S.atBlock i x := by
  ext j
  rw [join_apply]
  apply Finset.sum_congr rfl
  intro k _
  change S.weave F j k * _ = _
  by_cases h : S.part j = S.part k
  · rw [weave_apply, ite_eq_left h, atBlock_apply, ite_eq_left h.symm]
  · rw [weave_apply, ite_eq_right h, atBlock_apply, ite_eq_right (Ne.symm h), zero_mul, mul_zero]

theorem atBlock_weave_mulVec (F : I → Matrix ι ι R) (x : ι → R) (i : I) :
    S.atBlock i (S.weave F *ᵥ x) = S.atBlock i (F i *ᵥ S.atBlock i x) := by
  rw [weave_mulVec, atBlock_join]

theorem weave_mul_atBlock (F : I → Matrix ι ι R) (i : I) (h : S.Aligned (F i))
    (x : ι → R) :
    S.weave F *ᵥ S.atBlock i x = F i *ᵥ S.atBlock i x := by
  rw [← (S.aligned_weave _).atBlock_mulVec, atBlock_weave_mulVec, h.atBlock_mulVec]
  simp

theorem weave_mul (F G : I → Matrix ι ι R) (g : ∀ i, S.Aligned (G i)) :
    S.weave (F * G) = S.weave F * S.weave G := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec]
  apply S.ext_atBlock
  intro i
  rw [atBlock_weave_mulVec, Pi.mul_apply, ← mulVec_mulVec, atBlock_weave_mulVec,
    (S.aligned_weave G).atBlock_mulVec, weave_mul_atBlock _ _ _ (g i)]

theorem Aligned.join_mulVec {S} (h : Blocks.Aligned S A) (f : I → ι → R) :
    S.join (fun i => A *ᵥ f i) = A *ᵥ S.join f := by
  apply S.ext_atBlock
  intro i
  rw [atBlock_join, h.atBlock_mulVec, h.atBlock_mulVec, atBlock_join]

theorem scale_dot (c : I → R) (x y : ι → R) :
    S.scale c x ⬝ᵥ y = x ⬝ᵥ S.scale c y := by
  apply Finset.sum_congr rfl
  intro j _
  rw [scale_apply, scale_apply, mul_assoc, mul_left_comm]

theorem cut_dot (b : Set I) (x y : ι → R) :
    S.cut b x ⬝ᵥ y = x ⬝ᵥ S.cut b y :=
  S.scale_dot ..

theorem atBlock_dot (i : I) (x y : ι → R) :
    S.atBlock i x ⬝ᵥ y = x ⬝ᵥ S.atBlock i y :=
  S.cut_dot ..

end matrix

variable (S)

section star
variable [StarRing R]

theorem scale_star (c : I → R) (x : ι → R) :
    S.scale c (star x) = star (S.scale (star c) x) := by
  ext; simp [scale_apply, mul_comm]

theorem cut_star (b : Set I) (x : ι → R) :
    S.cut b (star x) = star (S.cut b x) := by
  ext j
  by_cases h : S.part j ∈ b <;> simp [h]

theorem atBlock_star (i : I) (x : ι → R) :
    S.atBlock i (star x) = star (S.atBlock i x) :=
  S.cut_star ..

end star

section sigma

variable {k : I → Type*}

def assemble : ((i : I) → k i → R) ≃ₗ[R] ((Σ i, k i) → R) where
  toFun f j := f j.1 j.2
  invFun x i j := x ⟨i,j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def project (i : I) : ((Σ i, k i) → R) →ₗ[R] (k i → R) :=
  (LinearMap.proj i).comp assemble.symm.toLinearMap

def embed (i : I) : (k i → R) →ₗ[R] ((Σ i, k i) → R) :=
  assemble.toLinearMap.comp (LinearMap.single R (fun j => k j → R) i)

theorem project_apply (i : I) (x : (Σ i, k i) → R) (j : k i) :
    project i x j = x ⟨i, j⟩ := rfl

theorem project_ext {x y : (Σ i, k i) → R} (h : ∀ i, project i x = project i y) : x = y :=
  assemble.symm.injective (funext h)

@[simp] theorem project_assemble (i : I) (f : (i : I) → k i → R) :
    project i (assemble f) = f i := rfl

@[simp] theorem project_embed (i : I) (x : k i → R) :
    project i (embed i x) = x :=
  by simp [embed]

@[simp] theorem project_embed_ne (i j : I) (h : i ≠ j) (x : k j → R) :
    project i (embed j x) = 0 :=
  by simp [embed, h]

@[simp] theorem project_scale (i : I) (c : I → R) (x : (Σ i, k i) → R) :
    project i ((sigma k).scale c x) = c i • project i x := rfl

theorem project_cut (i : I) (b : Set I) (x : (Σ i, k i) → R) :
    project i ((sigma k).cut b x) = if i ∈ b then project i x else 0 := by
  rw [cut, project_scale]; by_cases h : i ∈ b <;> simp [h]

@[simp] theorem project_atBlock (i j : I) (x : (Σ i, k i) → R) :
    project i ((sigma k).atBlock j x) = if i = j then project i x else 0 := by
  simp [atBlock, project_cut]

@[simp] theorem embed_project (i : I) (x : (Σ i, k i) → R) :
    embed i (project i x) = (sigma k).atBlock i x := by
  refine project_ext fun j => ?_
  obtain rfl | h := eq_or_ne j i <;> simp [*]

@[simp] theorem supported_embed (i : I) (x : k i → R) :
    (sigma k).Supported {i} (embed i x) :=
  supported_iff.mpr (by rw [← atBlock, ← embed_project, project_embed])

variable [DecidableEq I]

@[simp] theorem aligned_blockDiagonal (A : (i : I) → Matrix (k i) (k i) R) :
    (sigma k).Aligned (blockDiagonal' A) :=
  fun _ _ h => blockDiagonal'_apply_ne _ _ _ h

variable [Fintype I] [∀ i, Fintype (k i)]

@[simp] theorem project_mulVec (i : I) (A : (i : I) → Matrix (k i) (k i) R)
    (x : (Σ i, k i) → R) :
    project i (blockDiagonal' A *ᵥ x) = A i *ᵥ project i x := by
  ext j
  rw [project_apply, mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp [mulVec, dotProduct, project_apply]
  · intro l _ h
    simp [blockDiagonal'_apply_ne _ _ _ h.symm]
  · simp

@[simp] theorem mulVec_embed (A : (i : I) → Matrix (k i) (k i) R)
    (i : I) (x : k i → R) :
    blockDiagonal' A *ᵥ embed i x = embed i (A i *ᵥ x) := by
  refine project_ext fun j => ?_
  obtain rfl | h := eq_or_ne j i <;> simp [*]

end sigma

end Blocks
end OAI.NumberTheory.Transcendence.Arcs
