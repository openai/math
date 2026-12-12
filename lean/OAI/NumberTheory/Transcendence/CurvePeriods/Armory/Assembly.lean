module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Armory.Key
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-!
# Assembling comparisons (paper 6)

Given a class of primitive armed comparisons, we form a `CmpFamily` containing
all primitive comparisons, and still small enough to inherit Key via
`KeyFromArm`. Namely we take projections of arbitrary armed comparisons in
which every elementary loop action comes from a primitive factor.

The point is that this relaxed class is already closed under direct sums and
tensor products. The two constructions are similar: loops inherited from each of
two factors independently; their block actions on combined matrices obey
conjugation compatibilities by functoriality. Orbit-span arguments for these
loops reduce to separating the two factors. We package each construction
as a `Join`, to expose and prove the common features once for both.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Matrix NumberField
open scoped Kronecker

variable {K : Type} [Field K]
variable {n m d : Type} [Fintype n] [Fintype m] [Fintype d]
  [DecidableEq n] [DecidableEq m] [DecidableEq d]
variable {a : n → ℕ} {b : m → ℕ} {e : d → ℕ}

namespace ArmRepeat

def refl (A : Arm K n) : ArmRepeat A A where
  lift M := M
  entry i j := Or.inr ⟨i, j, fun _ => rfl⟩
  lift_one := rfl
  lift_mul _ _ := rfl
  lift_injective := id
  lift_tri := id
  lift_cmp _ _ := rfl
  lift_orient _ _ _ _ _ := rfl

def trans {A : Arm K n} {B : Arm K m} {C : Arm K d}
    (r : ArmRepeat A B) (s : ArmRepeat B C) : ArmRepeat A C where
  lift M := s.lift (r.lift M)
  entry i j := by
    rcases s.entry i j with hs|⟨k,l,hs⟩
    · left
      exact fun _ => hs _
    rcases r.entry k l with hr|⟨k',l',hr⟩
    · left
      intro R _ M
      rw [hs, hr, ← hs (1 : Matrix m m R), s.lift_one]
    · exact Or.inr ⟨k', l', fun M => (hs _).trans (hr M)⟩
  lift_one := by simp
  lift_mul _ _ := by rw [r.lift_mul, s.lift_mul]
  lift_injective h := r.lift_injective (s.lift_injective h)
  lift_tri h := s.lift_tri (r.lift_tri h)
  lift_cmp _ _ := by rw [r.lift_cmp, s.lift_cmp]
  lift_orient _ _ _ _ _ := by rw [r.lift_orient, s.lift_orient]

end ArmRepeat

/-! ## Common construction -/

namespace Arm

/-- Loop orbits. -/
def orbits (L : Set (Matrix n n ℤ)) (U : Set (n → ℤ)) : Set (n → ℤ) :=
  {x | ∃ l : List (Matrix n n ℤ), (∀ g ∈ l, g ∈ L) ∧ ∃ u ∈ U, l.prod *ᵥ u = x}

lemma zero_mem_orbits (L : Set (Matrix n n ℤ)) (U : Set (n → ℤ)) :
    0 ∈ orbits L (insert 0 U) :=
  ⟨[], by simp, 0, Set.mem_insert _ _, mulVec_zero _⟩

lemma span_orbits (A : Arm K n) (v : InfinitePlace K) :
    Submodule.span ℤ (orbits (A.loop v) (insert 0 A.units)) = ⊤ := by
  apply top_unique
  rw [← A.span v]
  apply Submodule.span_mono
  rintro _ ⟨l,hl,u,hu,rfl⟩
  exact ⟨l,hl,u,Set.mem_insert_of_mem _ hu,rfl⟩

lemma fixed' (A : Arm K n) {x} (hx : x ∈ insert 0 A.units) (v : InfinitePlace K) :
    A.cmp.mat v *ᵥ (fun i => (x i : ℂ)) = fun i => (x i : ℂ) := by
  rcases hx with rfl|hx
  · simp only [Pi.zero_apply, Int.cast_zero]; exact mulVec_zero _
  exact A.fixed hx v

lemma orient_fixed' (A : Arm K n) {x} (hx : x ∈ insert 0 A.units)
    (v : InfinitePlace K) (σ : qbar →+* ℂ) (t : ℕ) [NeZero t] :
    A.orient v σ t *ᵥ (fun i => (x i : ZMod t)) = fun i => (x i : ZMod t) := by
  rcases hx with rfl|hx
  · simp only [Pi.zero_apply, Int.cast_zero]; exact mulVec_zero _
  exact A.orient_fixed hx v σ t

def Selector
    (f : ∀ {R : Type} [CommRing R], Matrix n n R → Matrix d d R) : Prop :=
  ∀ (i j : d),
    (∀ {R : Type} [CommRing R] (M : Matrix n n R), f M i j = (1 : Matrix d d R) i j) ∨
    (∃ k l, ∀ {R : Type} [CommRing R] (M : Matrix n n R), f M i j = M k l)

/-- Simultaneous construction functorial on matrices and vectors.
Additional properties to control graded triangularity, entry complexity,
faithfulness when operating on each factor, and spanning. -/
structure Join (a : n → ℕ) (b : m → ℕ) (e : d → ℕ) where
  mat {R : Type} [CommRing R] : Matrix n n R → Matrix m m R → Matrix d d R
  vec {R : Type} [CommRing R] : (n → R) → (m → R) → (d → R)
  one {R : Type} [CommRing R] : mat (1 : Matrix n n R) 1 = 1
  mul {R : Type} [CommRing R] (M M' : Matrix n n R) (N N' : Matrix m m R) :
    mat (M * M') (N * N') = mat M N * mat M' N'
  mulVec {R : Type} [CommRing R] (M : Matrix n n R) (N : Matrix m m R) (x y) :
    mat M N *ᵥ vec x y = vec (M *ᵥ x) (N *ᵥ y)
  cast_vec {R : Type} [CommRing R] (x y) :
    (fun i => ((vec x y i : ℤ) : R)) = vec (fun i => (x i : R)) (fun i => (y i : R))
  tri {R : Type} [CommRing R] {M : Matrix n n R} {N : Matrix m m R} :
    M.BlockTriangular a → N.BlockTriangular b → (mat M N).BlockTriangular e
  unitri {R : Type} [CommRing R] {M : Matrix n n R} {N : Matrix m m R} :
    M.BlockUnitriangular a → N.BlockUnitriangular b → (mat M N).BlockUnitriangular e
  left : Selector fun M => mat M 1
  right : Selector fun N => mat 1 N
  injL {R : Type} [CommRing R] : Function.Injective fun M : Matrix n n R => mat M 1
  injR {R : Type} [CommRing R] : Function.Injective fun N : Matrix m m R => mat 1 N
  span {X : Set (n → ℤ)} {Y : Set (m → ℤ)} : 0 ∈ X → 0 ∈ Y →
    Submodule.span ℤ X = ⊤ → Submodule.span ℤ Y = ⊤ →
    Submodule.span ℤ (Set.image2 vec X Y) = ⊤

namespace Join
variable (J : Join a b e) {R : Type} [CommRing R]
variable {M : Matrix n n R} {N : Matrix m m R}

def repeatL : Repeat a e where
  lift M := J.mat M 1
  entry := J.left
  lift_one := J.one
  lift_mul _ _ := by rw [← J.mul, one_mul]
  lift_injective h := J.injL h
  lift_tri h := J.unitri h blockUnitriangular_one

def repeatR : Repeat b e where
  lift N := J.mat 1 N
  entry := J.right
  lift_one := J.one
  lift_mul _ _ := by rw [← J.mul, one_mul]
  lift_injective h := J.injR h
  lift_tri h := J.unitri blockUnitriangular_one h

lemma split (M : Matrix n n R) (N : Matrix m m R) :
    J.repeatL.lift M * J.repeatR.lift N = J.mat M N := by
  change J.mat _ _ * J.mat _ _ = _
  rw [← J.mul, mul_one, one_mul]

lemma unit (hM : IsUnit M) (hN : IsUnit N) : IsUnit (J.mat M N) := by
  rw [← J.split]
  exact (J.repeatL.isUnit_lift hM).mul (J.repeatR.isUnit_lift hN)

lemma inv (hM : IsUnit M) (hN : IsUnit N) :
    (J.mat M N)⁻¹ = J.mat M⁻¹ N⁻¹ := by
  let := hM.invertible
  let := hN.invertible
  apply inv_eq_right_inv
  rw [← J.mul, mul_inv_of_invertible, mul_inv_of_invertible, J.one]

variable {J}

lemma repeat_orbits
    {L : Set (Matrix n n ℤ)} {R : Set (Matrix m m ℤ)}
    {X : Set (n → ℤ)} {Y : Set (m → ℤ)} :
    Set.image2 J.vec (orbits L X) (orbits R Y) ⊆
      orbits (J.repeatL.lift '' L ∪ J.repeatR.lift '' R) (Set.image2 J.vec X Y) := by
  rintro _ ⟨_,⟨l,hl,x,hx,rfl⟩,_,⟨r,hr,y,hy,rfl⟩,rfl⟩
  refine ⟨l.map J.repeatL.liftHom ++ r.map J.repeatR.liftHom,
    ?_, J.vec x y, ⟨x,hx,y,hy,rfl⟩, ?_⟩
  · simp only [List.mem_append, List.mem_map]
    rintro _ (⟨g,hg,rfl⟩|⟨g,hg,rfl⟩)
    · exact Or.inl ⟨_, hl g hg, rfl⟩
    · exact Or.inr ⟨_, hr g hg, rfl⟩
  rw [List.prod_append, ← map_list_prod, ← map_list_prod]
  change (J.repeatL.lift _ * J.repeatR.lift _) *ᵥ _ = _
  rw [J.split, J.mulVec]

variable (A : Arm K n) (B : Arm K m) (J : Join A.grade B.grade e)

/-- Apply a join rule to two armed comparisons. -/
def build : Arm K d where
  cmp := .ofUnit (fun v => J.mat (A.cmp.mat v) (B.cmp.mat v))
    fun v => J.unit (A.cmp.unit v) (B.cmp.unit v)
  grade := e
  tri v := J.tri (A.tri v) (B.tri v)
  loop v := J.repeatL.lift '' A.loop v ∪ J.repeatR.lift '' B.loop v
  loop_tri := by
    rintro v _ (⟨g,hg,rfl⟩|⟨g,hg,rfl⟩)
    · exact J.repeatL.lift_tri (A.loop_tri hg)
    · exact J.repeatR.lift_tri (B.loop_tri hg)
  loop_inv := by
    rintro v _ (⟨g,hg,rfl⟩|⟨g,hg,rfl⟩)
    · exact Or.inl ⟨_, A.loop_inv hg, J.repeatL.lift_inv (A.loop_tri hg).isUnit⟩
    · exact Or.inr ⟨_, B.loop_inv hg, J.repeatR.lift_inv (B.loop_tri hg).isUnit⟩
  orient v σ t _ := J.mat (A.orient v σ t) (B.orient v σ t)
  orient_unit _ _ _ _ := J.unit (A.orient_unit ..) (B.orient_unit ..)
  orient_high _ _ _ := by rw [A.orient_high, B.orient_high, J.one]
  units := Set.image2 J.vec (insert 0 A.units) (insert 0 B.units)
  fixed := by
    rintro _ ⟨x,hx,y,hy,rfl⟩ v
    rw [Comparison.mat_ofUnit, J.cast_vec, J.mulVec, A.fixed' hx, B.fixed' hy]
  orient_fixed := by
    rintro _ ⟨x,hx,y,hy,rfl⟩ v σ t _
    rw [J.cast_vec, J.mulVec, A.orient_fixed' hx, B.orient_fixed' hy]
  span v := by
    apply top_unique
    rw [← J.span (zero_mem_orbits ..) (zero_mem_orbits ..)
      (A.span_orbits v) (B.span_orbits v)]
    exact Submodule.span_mono repeat_orbits

lemma build_cmp (v) :
    (J.build A B).cmp.mat v = J.mat (A.cmp.mat v) (B.cmp.mat v) := rfl

lemma build_orient (v σ t) [NeZero t] :
    (J.build A B).orient v σ t = J.mat (A.orient v σ t) (B.orient v σ t) := rfl

def armL : ArmRepeat A (J.build A B) where
  toRepeat := J.repeatL
  lift_cmp v M := by
    let := (B.cmp.unit v).invertible
    rw [J.build_cmp, J.inv (A.cmp.unit v) (B.cmp.unit v)]
    change J.mat _ 1 = _ * J.mat _ 1 * _
    rw [← J.mul, ← J.mul, mul_one, mul_inv_of_invertible]
  lift_orient v σ t _ M := by
    let := (B.orient_unit v σ t).invertible
    rw [J.build_orient, J.inv (A.orient_unit ..) (B.orient_unit ..)]
    change J.mat _ 1 = _ * J.mat _ 1 * _
    rw [← J.mul, ← J.mul, mul_one, inv_mul_of_invertible]

def armR : ArmRepeat B (J.build A B) where
  toRepeat := J.repeatR
  lift_cmp v M := by
    let := (A.cmp.unit v).invertible
    rw [J.build_cmp, J.inv (A.cmp.unit v) (B.cmp.unit v)]
    change J.mat 1 _ = _ * J.mat 1 _ * _
    rw [← J.mul, ← J.mul, mul_one, mul_inv_of_invertible]
  lift_orient v σ t _ M := by
    let := (A.orient_unit v σ t).invertible
    rw [J.build_orient, J.inv (A.orient_unit ..) (B.orient_unit ..)]
    change J.mat 1 _ = _ * J.mat 1 _ * _
    rw [← J.mul, ← J.mul, mul_one, inv_mul_of_invertible]

variable {A B}

lemma lifted [NumberField K] {P : ArmClass} {i : Arith.RootI K}
    (hA : A.Lifted P i) (hB : B.Lifted P i) :
    (J.build A B).Lifted P i := by
  rintro v _ (⟨g,hg,rfl⟩|⟨g,hg,rfl⟩)
  · obtain ⟨d,fd,dd,C,hC,r,x,hx,rfl⟩ := hA hg
    exact ⟨d,fd,dd,C,hC,r.trans (J.armL A B),x,hx,rfl⟩
  · obtain ⟨d,fd,dd,C,hC,r,x,hx,rfl⟩ := hB hg
    exact ⟨d,fd,dd,C,hC,r.trans (J.armR A B),x,hx,rfl⟩

end Join

/-! ## Direct sums -/

open Groups

variable (a b) in
def sum : Join a b (Sum.elim a b) where
  mat M N := fromBlocks M 0 0 N
  vec := Sum.elim
  one := fromBlocks_one
  mul _ _ _ _ := by simp [fromBlocks_multiply]
  mulVec := fromBlocks_mulVec_sumElim_diag
  cast_vec _ _ := by ext (_|_) <;> rfl
  tri h k := by
    rintro (i|i) (j|j) hij
    · exact h hij
    · rfl
    · rfl
    · exact k hij
  unitri := BlockUnitriangular.fromBlocks
  left := by
    rintro (i|i) (j|j)
    · exact Or.inr ⟨i,j,fun _ => rfl⟩
    all_goals left; intros; simp [one_apply]
  right := by
    rintro (i|i) (j|j)
    · left; intros; simp [one_apply]
    · left; intros; simp
    · left; intros; simp
    · exact Or.inr ⟨i,j,fun _ => rfl⟩
  injL h := (fromBlocks_inj.mp h).1
  injR h := (fromBlocks_inj.mp h).2.2.2
  span {X Y} hX hY sx sy := by
    apply top_unique
    let T := (vecSumEquiv n m ℤ).toLinearMap
    have h : T '' (X ×ˢ Y) ⊆ Set.image2 Sum.elim X Y := by
      rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact ⟨x,hx,y,hy,rfl⟩
    apply le_trans _ (Submodule.span_mono h)
    rw [← Submodule.map_span, Submodule.span_prod_eq _ hX hY, sx, sy]
    simp [T]

/-! ## Tensor products -/

lemma strict_add {x y : ℕ × ℕ} (h : x < y) : x.1 + x.2 < y.1 + y.2 := by
  have h₁ := h.le.1
  have h₂ := h.le.2
  have : ¬(y.1 ≤ x.1 ∧ y.2 ≤ x.2) := h.not_ge
  omega

variable (a b) in
def prod [Nonempty n] [Nonempty m] :
    Join a b (fun i : n × m => a i.1 + b i.2) where
  mat M N := M ⊗ₖ N
  vec x y := vecTensor x y
  one := one_kronecker_one
  mul := mul_kronecker_mul
  mulVec := kronecker_mulVec_vecTensor
  cast_vec _ _ := funext fun _ => Int.cast_mul ..
  tri h k := by
    intro i j hij
    by_contra hn
    have h₁ : a i.1 ≤ a j.1 := le_of_not_gt fun g => left_ne_zero_of_mul hn (h g)
    have h₂ : b i.2 ≤ b j.2 := le_of_not_gt fun g => right_ne_zero_of_mul hn (k g)
    exact hij.not_ge (add_le_add h₁ h₂)
  unitri h k := (h.kronecker k).mono (fun _ _ hij => strict_add hij)
  left := by
    intro i j
    by_cases h : i.2 = j.2
    · right
      exact ⟨i.1, j.1, by intros; simp [kroneckerMap_apply, one_apply, ite_eq_left h]⟩
    left
    intros
    have : i ≠ j := fun g => h (congrArg _ g)
    simp [kroneckerMap_apply, one_apply, h, this]
  right := by
    intro i j
    by_cases h : i.1 = j.1
    · right
      exact ⟨i.2, j.2, by intros; simp [kroneckerMap_apply, one_apply, ite_eq_left h]⟩
    left
    intros
    have : i ≠ j := fun g => h (congrArg _ g)
    simp [kroneckerMap_apply, one_apply, h, this]
  injL h := by
    obtain ⟨k⟩ := ‹Nonempty m›
    ext i j
    simpa [kroneckerMap_apply] using congrArg (fun M => M (i,k) (j,k)) h
  injR h := by
    obtain ⟨k⟩ := ‹Nonempty n›
    ext i j
    simpa [kroneckerMap_apply] using congrArg (fun M => M (k,i) (k,j)) h
  span _ _ sx sy := by
    rw [← Submodule.map₂_span_span, sx, sy]
    apply top_unique
    intro v hv; clear hv
    induction v using vecTensor_induction with
    | tmul _ _ => exact Submodule.apply_mem_map₂ _ trivial trivial
    | add _ _ hu hv => exact Submodule.add_mem _ hu hv

/-! ## The family -/

variable (K n) in
def trivialArm : Arm K n where
  cmp := 1
  grade := 0
  tri _ := by intro i j h; exact (lt_irrefl _ h).elim
  loop _ := ∅
  loop_tri h := h.elim
  loop_inv h := h.elim
  orient _ _ _ _ := 1
  orient_unit _ _ _ _ := isUnit_one
  orient_high _ _ _ := rfl
  units := Set.univ
  fixed _ _ := by simp
  orient_fixed _ _ _ _ _ := one_mulVec _
  span _ := by
    apply top_unique
    intro x _
    exact Submodule.subset_span ⟨[], by simp, x, trivial, by simp⟩

end Arm

namespace ArmClass

open Arith

variable [NumberField K] (P : ArmClass) (i : RootI K)
variable {n m : Type} [Fintype n] [Fintype m]

/-- Comparisons that are projections of assembled arms. -/
def Assembled (cmp : Comparison K n) : Prop :=
  ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (A : Arm K d),
    A.Lifted P i ∧ Nonempty (Projection A.cmp cmp)

variable {P i} {x : Comparison K n} {y : Comparison K m}

lemma Assembled.of_lifted [DecidableEq n] {A : Arm K n} (h : A.Lifted P i) :
    P.Assembled i A.cmp :=
  ⟨n, _, _, A, h, ⟨.refl _⟩⟩

lemma Assembled.one : P.Assembled i (1 : Comparison K n) := by
  classical
  exact .of_lifted (A := Arm.trivialArm K n) (fun _ _ h => False.elim h)

lemma Assembled.quot (hx : P.Assembled i x) (p : Projection x y) : P.Assembled i y := by
  obtain ⟨d,fd,dd,A,hA,⟨q⟩⟩ := hx
  exact ⟨d,fd,dd,A,hA,⟨q.trans p⟩⟩

lemma Assembled.sum (hx : P.Assembled i x) (hy : P.Assembled i y) :
    P.Assembled i (x.sum y) := by
  obtain ⟨d,fd,dd,A,hA,⟨p⟩⟩ := hx
  obtain ⟨f,ff,df,B,hB,⟨q⟩⟩ := hy
  have h : P.Assembled i (A.cmp.sum B.cmp) :=
    .of_lifted ((Arm.sum ..).lifted hA hB)
  exact h.quot (p.sum q)

lemma Assembled.prod (hx : P.Assembled i x) (hy : P.Assembled i y) :
    P.Assembled i (x.prod y) := by
  obtain ⟨d,fd,dd,A,hA,⟨p⟩⟩ := hx
  obtain ⟨f,ff,df,B,hB,⟨q⟩⟩ := hy
  suffices h : P.Assembled i (A.cmp.prod B.cmp) from h.quot (p.prod q)
  rcases isEmpty_or_nonempty (d × f) with hemp|⟨a,b⟩
  · have : A.cmp.prod B.cmp = 1 := Comparison.ext _ _ (fun _ => Subsingleton.elim ..)
    rw [this]
    exact .one
  · have : Nonempty d := ⟨a⟩
    have : Nonempty f := ⟨b⟩
    exact .of_lifted ((Arm.prod ..).lifted hA hB)

variable (P i) in
/-- The comparison family associated to a primitive class; closed under sums,
products and projections as required. -/
def family : CmpFamily K where
  mem := P.Assembled i
  one := .one
  sum := Assembled.sum
  prod := Assembled.prod
  quot p h := h.quot p

lemma family_mem [DecidableEq n] {A : Arm K n} (h : P.mem i A) : (P.family i).mem A.cmp :=
  Assembled.of_lifted (fun _ g hg => ⟨n, _, _, A, h, .refl A, g, hg, rfl⟩)

theorem family_key (h : KeyFromArm P) [DecidableEq n] (hx : (P.family i).mem x) :
    Key i x := by
  obtain ⟨d,fd,dd,A,hA,⟨p⟩⟩ := hx
  exact h K i d A hA n x p

end ArmClass
end OAI.NumberTheory.Transcendence.CurvePeriods
