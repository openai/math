module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Spaces
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableBlocks
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.Ideal.Prime

/-!
# Configurations of lines

The elementary presheaves we'll use to compare the general linear
group with its diagonal torus.

Here we work over any commutative ring. Use **actual columns** modulo
units. "Good" means extendable to basis. We don't need representability
or the relation with points of projective space.
-/

@[expose] public section
noncomputable section

open CategoryTheory Equiv Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK

open Space KTheory.Stable

abbrev RingSpace := Space CommRingCat.{0}

variable {n : ℕ} {R S T : CommRingCat.{0}}

/-- All vectors of length n mod unit-scaling. -/
def Ray (n : ℕ) (R : CommRingCat.{0}) : Type :=
  Quotient (MulAction.orbitRel Rˣ (Fin n → R))

namespace Ray

def mk (v : Fin n → R) : Ray n R := Quotient.mk _ v

lemma eq_mk_iff (v w : Fin n → R) :
    mk v = mk w ↔ ∃ a : Rˣ, (a : R) • w = v :=
  Quotient.eq

@[simp] lemma mk_smul (a : Rˣ) (v : Fin n → R) : mk ((a : R) • v) = mk v :=
  (eq_mk_iff ..).mpr ⟨a, rfl⟩

lemma mk_surjective : Function.Surjective (mk : (Fin n → R) → Ray n R) :=
  Quotient.mk_surjective

def lift {α : Sort*} (g : (Fin n → R) → α)
    (h : ∀ (a : Rˣ) v, g ((a : R) • v) = g v) : Ray n R → α :=
  Quotient.lift g (by rintro _ v ⟨a, rfl⟩; exact h a v)

def map (f : R ⟶ S) : Ray n R → Ray n S :=
  lift (fun v => mk (f ∘ v)) fun a v =>
    (eq_mk_iff ..).mpr ⟨Units.map f.hom.toMonoidHom a, funext fun i => (map_mul f.hom (a : R) (v i)).symm⟩

lemma map_mk (f : R ⟶ S) (v : Fin n → R) : map f (mk v) = mk (f ∘ v) := rfl

@[simp] lemma map_id (x : Ray n R) : map (𝟙 R) x = x := by
  obtain ⟨_, rfl⟩ := mk_surjective x; rfl

lemma map_comp (f : R ⟶ S) (g : S ⟶ T) (x : Ray n R) :
    map (f ≫ g) x = map g (map f x) := by
  obtain ⟨_, rfl⟩ := mk_surjective x; rfl

instance : SMul (GL (Fin n) R) (Ray n R) where
  smul M := lift (fun v => mk (M.val *ᵥ v)) (by intros; rw [mulVec_smul, mk_smul])

lemma smul_mk (M : GL (Fin n) R) (v : Fin n → R) :
    M • mk v = mk (M.val *ᵥ v) := rfl

instance : MulAction (GL (Fin n) R) (Ray n R) where
  one_smul x := by
    obtain ⟨v, rfl⟩ := mk_surjective x
    rw [smul_mk, Units.val_one, one_mulVec]
  mul_smul M N x := by
    obtain ⟨v, rfl⟩ := mk_surjective x
    rw [smul_mk, smul_mk, smul_mk, mulVec_mulVec, Units.val_mul]

lemma map_smul (f : R ⟶ S) (M : GL (Fin n) R) (x : Ray n R) :
    map f (M • x) = GeneralLinearGroup.map f.hom M • map f x := by
  obtain ⟨v, rfl⟩ := mk_surjective x
  exact congrArg mk (funext (f.hom.map_mulVec M.val v))

/-! ## Basis rays and configurations -/

def rays (M : GL (Fin n) R) (i : Fin n) : Ray n R := mk (M.val.col i)

lemma map_rays (f : R ⟶ S) (M : GL (Fin n) R) (i) :
    map f (rays M i) = rays (GeneralLinearGroup.map f.hom M) i := rfl

lemma rays_mul (M N : GL (Fin n) R) (i) : rays (M*N) i = M • rays N i := rfl

lemma rays_perm (M : GL (Fin n) R) (σ : Perm (Fin n)) (i) :
    rays (M * permMatrix R σ) i = rays M (σ i) := by
  unfold rays
  congr 1
  ext j
  rw [col_apply, col_apply, Units.val_mul, Matrix.mul_apply]
  simp [permMatrix_apply]

lemma col_diag (M : GL (Fin n) R) (a : Tor (Fin n) R) (i) :
    (M * Tor.diagonal R _ a).val.col i = (a i : R) • M.val.col i := by
  ext j
  rw [col_apply, Units.val_mul, Tor.diagonal_val, Matrix.mul_diagonal, mul_comm]
  rfl

lemma rays_diag (M : GL (Fin n) R) (a : Tor (Fin n) R) :
    rays (M * Tor.diagonal R _ a) = rays M := by
  funext i
  unfold rays
  rw [col_diag, mk_smul]

lemma lift_matrix (A : Matrix (Fin n) (Fin n) R) (M : GL (Fin n) R)
    (h : ∀ i, mk (A.col i) = rays M i) :
    ∃ a : Tor (Fin n) R, A = (M * Tor.diagonal R _ a).val := by
  choose a ha using fun i => (eq_mk_iff ..).mp (h i)
  exact ⟨a, Matrix.ext fun j i => congrFun ((ha i).symm.trans (col_diag M a i).symm) j⟩

lemma rays_eq_iff (M N : GL (Fin n) R) :
    rays M = rays N ↔ ∃ a, M = N * Tor.diagonal R _ a := by
  constructor
  · intro h
    obtain ⟨a, e⟩ := lift_matrix M.val N (congrFun h)
    exact ⟨a, Units.ext e⟩
  · rintro ⟨a, rfl⟩; exact rays_diag ..

def Frame (x : Fin n → Ray n R) : Prop :=
  ∃ M, rays M = x

lemma frame_rays (M : GL (Fin n) R) : Frame (rays M) := ⟨M, rfl⟩

lemma Frame.map {x : Fin n → Ray n R} (h : Frame x) (f : R ⟶ S) :
    Frame (fun i => Ray.map f (x i)) := by
  obtain ⟨M, rfl⟩ := h
  exact ⟨GeneralLinearGroup.map f.hom M, rfl⟩

lemma Frame.smul {x : Fin n → Ray n R} (h : Frame x) (M : GL (Fin n) R) :
    Frame (fun i => M • x i) := by
  obtain ⟨N, rfl⟩ := h
  exact ⟨M*N, rfl⟩

lemma Frame.perm {x : Fin n → Ray n R} (h : Frame x) (σ : Perm (Fin n)) :
    Frame (x ∘ σ) := by
  obtain ⟨M, rfl⟩ := h
  exact ⟨_, funext (rays_perm M σ)⟩

lemma frame_iff_det (x : Fin n → Ray n R) (M : Matrix (Fin n) (Fin n) R)
    (h : ∀ i, mk (M.col i) = x i) : Frame x ↔ IsUnit M.det := by
  rw [← isUnit_iff_isUnit_det]
  constructor
  · rintro ⟨N, rfl⟩
    obtain ⟨a, e⟩ := lift_matrix M N h
    rw [e]
    exact Units.isUnit _
  · rintro ⟨N, rfl⟩
    exact ⟨N, funext h⟩

def Good (x : Ray (n+1) R) : Prop :=
  ∃ M, rays M 0 = x

lemma Frame.good {x : Fin (n+1) → Ray (n+1) R} (h : Frame x) (i) : Good (x i) := by
  obtain ⟨M, rfl⟩ := h
  exact ⟨M * permMatrix R (swap 0 i), by rw [rays_perm, swap_apply_left]⟩

lemma Good.map {x : Ray (n+1) R} (h : Good x) (f : R ⟶ S) : Good (Ray.map f x) := by
  obtain ⟨M, rfl⟩ := h
  exact ⟨GeneralLinearGroup.map f.hom M, rfl⟩

lemma Good.smul {x : Ray (n+1) R} (h : Good x) (M : GL (Fin (n+1)) R) : Good (M • x) := by
  obtain ⟨N, rfl⟩ := h
  exact ⟨M*N, rfl⟩

def Sep (x y : Ray (n+2) R) : Prop :=
  ∃ M, rays M 0 = x ∧ rays M (Fin.succ 0) = y

lemma Frame.sep {x : Fin (n+2) → Ray (n+2) R} (h : Frame x) :
    Sep (x 0) (x (Fin.succ 0)) := by
  obtain ⟨M, rfl⟩ := h
  exact ⟨M, rfl, rfl⟩

lemma Sep.left {x y : Ray (n+2) R} (h : Sep x y) : Good x := by
  obtain ⟨M, rfl, _⟩ := h
  exact ⟨M, rfl⟩

lemma Sep.symm {x y : Ray (n+2) R} (h : Sep x y) : Sep y x := by
  obtain ⟨M, rfl, rfl⟩ := h
  exact ⟨M * permMatrix R (swap 0 _), by rw [rays_perm, swap_apply_left],
    by rw [rays_perm, swap_apply_right]⟩

lemma Sep.right {x y : Ray (n+2) R} (h : Sep x y) : Good y := h.symm.left

lemma Sep.map {x y : Ray (n+2) R} (h : Sep x y) (f : R ⟶ S) :
    Sep (Ray.map f x) (Ray.map f y) := by
  obtain ⟨M, rfl, rfl⟩ := h
  exact ⟨GeneralLinearGroup.map f.hom M, rfl, rfl⟩

lemma Sep.smul {x y : Ray (n+2) R} (h : Sep x y) (M : GL (Fin (n+2)) R) :
    Sep (M • x) (M • y) := by
  obtain ⟨N, rfl, rfl⟩ := h
  exact ⟨M*N, rfl, rfl⟩

/-! ## Pinning the first ray to a specific axis -/

def axis (n : ℕ) (R : CommRingCat.{0}) : Ray (n+1) R := rays 1 0

lemma axis_good : Good (axis n R) := ⟨1, rfl⟩

lemma map_axis (f : R ⟶ S) : map f (axis n R) = axis n S := by
  rw [axis, map_rays, map_one]; rfl

lemma smul_axis (M : GL (Fin (n+1)) R) : M • axis n R = rays M 0 := by
  rw [axis, ← rays_mul, mul_one]

def tail : Ray (n+1) R → Ray n R :=
  lift (fun v => mk (vecTail v)) (fun a v => mk_smul a (vecTail v))

lemma tail_mk (v : Fin (n+1) → R) : tail (mk v) = mk (vecTail v) := rfl

lemma map_tail (f : R ⟶ S) (x : Ray (n+1) R) : map f x.tail = (map f x).tail := by
  obtain ⟨v, rfl⟩ := mk_surjective x; rfl

def pad : Ray n R → Ray (n+1) R :=
  lift (fun v => mk (vecCons 0 v)) fun a v => (eq_mk_iff ..).mpr ⟨a, by
    funext i
    cases i using Fin.cases <;> simp⟩

lemma pad_mk (v : Fin n → R) : pad (mk v) = mk (vecCons 0 v) := rfl

@[simp] lemma tail_pad (x : Ray n R) : x.pad.tail = x := by
  obtain ⟨v, rfl⟩ := mk_surjective x; rw [pad_mk, tail_mk, tail_cons]

lemma map_cons (f : R ⟶ S) (r : R) (v : Fin n → R) :
    map f (mk (vecCons r v)) = mk (vecCons (f r) (f ∘ v)) := by
  rw [map_mk]
  congr 1
  funext i
  cases i using Fin.cases <;> simp

lemma map_pad (f : R ⟶ S) (x : Ray n R) : map f x.pad = (map f x).pad := by
  obtain ⟨v, rfl⟩ := mk_surjective x; rw [pad_mk, map_cons, map_zero]; rfl

def scale (r : R) : Ray (n+1) R → Ray (n+1) R :=
  lift (fun v => mk (vecCons (r * v 0) (vecTail v))) fun a _ => (eq_mk_iff ..).mpr ⟨a, by
    funext i
    cases i using Fin.cases
    · simp [mul_left_comm]
    · rw [Pi.smul_apply, cons_val_succ, cons_val_succ]; rfl⟩

lemma scale_mk (r : R) (v : Fin (n+1) → R) :
    scale r (mk v) = mk (vecCons (r * v 0) (vecTail v)) := rfl

@[simp] lemma scale_zero (x : Ray (n+1) R) : scale (0:R) x = x.tail.pad := by
  obtain ⟨v, rfl⟩ := mk_surjective x; rw [scale_mk, zero_mul]; rfl

@[simp] lemma scale_one (x : Ray (n+1) R) : scale (1:R) x = x := by
  obtain ⟨v, rfl⟩ := mk_surjective x
  rw [scale_mk, one_mul]
  exact congrArg mk (Fin.cons_self_tail v)

@[simp] lemma tail_scale (r : R) (x : Ray (n+1) R) : (scale r x).tail = x.tail := by
  obtain ⟨v, rfl⟩ := mk_surjective x
  rw [scale_mk, tail_mk, tail_cons]; rfl

lemma map_scale (f : R ⟶ S) (r : R) (x : Ray (n+1) R) :
    map f (scale r x) = scale (f r) (map f x) := by
  obtain ⟨v, rfl⟩ := mk_surjective x; rw [scale_mk, map_cons, map_mul]; rfl

lemma frame_axis (x : Fin (n+1) → Ray (n+1) R) (hx : x 0 = axis n R) :
    Frame x ↔ Frame (fun i : Fin n => (x i.succ).tail) := by
  choose v hv using fun i : Fin n => mk_surjective (x i.succ)
  let e := (1 : Matrix (Fin (n+1)) (Fin (n+1)) R).col 0
  let A : Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.of fun i j => vecCons e v j i
  have col j : mk (A.col j) = x j := by
    change mk (vecCons e v j) = _
    cases j using Fin.cases
    · rw [cons_val_zero, hx]; rfl
    · rw [cons_val_succ, hv]
  have c0 i : A i 0 = if i = 0 then 1 else 0 := by simp [A, e, one_apply]
  rw [frame_iff_det x A col, frame_iff_det _ (A.submatrix Fin.succ Fin.succ)
    (fun i => congrArg tail (col i.succ)), det_succ_column_zero]
  simp [c0]

lemma sep_axis (y : Ray (n+2) R) :
    Sep (axis (n+1) R) y ↔ Good y.tail := by
  constructor
  · rintro ⟨M, h, rfl⟩
    exact ((frame_axis _ h).mp (frame_rays M)).good 0
  · rintro ⟨M, h⟩
    let x := vecCons (axis (n+1) R)
      (vecCons y fun i : Fin n => (rays M i.succ).pad)
    have h0 : x 0 = axis (n+1) R := rfl
    have h1 : x (Fin.succ 0) = y := by unfold x; rw [cons_val_succ, cons_val_zero]
    rw [← h0, ← h1]
    apply Frame.sep
    rw [frame_axis _ h0]
    refine ⟨M, ?_⟩
    funext i
    cases i using Fin.cases
    · rw [h1, h]
    · unfold x; rw [cons_val_succ, cons_val_succ, tail_pad]

/-! ## Affine chart -/

lemma unit_column {v : Fin (n+1) → R} (i) (h : IsUnit (v i)) :
    ∃ M : GL (Fin (n+1)) R, M.val = updateCol 1 i v := by
  let I : Matrix (Fin (n+1)) (Fin (n+1)) R := 1
  have det : (I.updateCol i v).det = v i := by
    simpa [I, one_apply] using det_updateCol_sum I i v
  exact (isUnit_iff_isUnit_det _).mpr (det.symm ▸ h)

lemma good_of_unit {v : Fin (n+1) → R} (i) (h : IsUnit (v i)) :
    Good (mk v) := by
  obtain ⟨M, hM⟩ := unit_column _ h
  replace hM : rays M i = mk v := by
    unfold rays
    rw [hM]
    congr 1
    funext j; simp
  exact hM ▸ (frame_rays M).good i

lemma Good.local_rep {x : Ray (n+1) R} (hx : Good x) (p : Ideal R) (hp : p.IsPrime) :
    ∃ (v : Fin (n+1) → R), mk v = x ∧ ∃ i, v i ∉ p := by
  obtain ⟨M, rfl⟩ := hx
  refine ⟨M.val.col 0, rfl, ?_⟩
  by_contra! h
  apply hp.one_notMem
  rw [← Matrix.one_apply_eq (0 : Fin (n+1)), ← M.inv_val, Matrix.mul_apply]
  exact Submodule.sum_mem _ fun i _ => p.mul_mem_left _ (h i)

lemma good_one (v : Fin 1 → R) : Good (mk v) ↔ IsUnit (v 0) := by
  refine ⟨?_, good_of_unit 0⟩
  rintro ⟨M, h⟩
  obtain ⟨a, e⟩ := (eq_mk_iff ..).mp h.symm
  rw [← e, Pi.smul_apply, smul_eq_mul]
  refine a.isUnit.mul ?_
  simpa [det_fin_one] using Matrix.isUnits_det_units M

def chart (v : Fin n → R) : Ray (n+1) R := mk (vecCons 1 v)

lemma map_chart (f : R ⟶ S) (v : Fin n → R) :
    map f (chart v) = chart (f ∘ v) := by rw [chart, map_cons, map_one]; rfl

lemma chart_zero : chart (0 : Fin n → R) = axis n R := by
  unfold chart axis rays
  congr 1
  funext i; cases i using Fin.cases <;> simp [one_apply]

lemma chart_good (v : Fin n → R) : Good (chart v) :=
  good_of_unit 0 (by simp)

lemma tail_chart (v : Fin n → R) : (chart v).tail = mk v := by
  rw [chart, tail_mk, tail_cons]

lemma chart_injective : Function.Injective (chart : (Fin n → R) → _) := by
  intro v w h
  obtain ⟨a, e⟩ := (eq_mk_iff ..).mp h
  have : (a:R) = 1 := by simpa using congrFun e 0
  rw [this, one_smul] at e
  simpa only [tail_cons] using congrArg vecTail e.symm

lemma in_chart (v : Fin (n+1) → R) (h : IsUnit (v 0)) :
    ∃ w, chart w = mk v := by
  obtain ⟨a, ha⟩ := h
  refine ⟨vecTail ((↑a⁻¹:R) • v), (eq_mk_iff ..).mpr ⟨a⁻¹, ?_⟩⟩
  funext i
  cases i using Fin.cases
  · rw [cons_val_zero, Pi.smul_apply, smul_eq_mul, ← ha, Units.inv_mul]
  · rw [cons_val_succ]; rfl

lemma eq_axis {x : Ray 1 R} (h : Good x) : x = axis 0 R := by
  obtain ⟨v, rfl⟩ := mk_surjective x
  obtain ⟨w, e⟩ := in_chart v ((good_one v).mp h)
  rw [← e, Subsingleton.elim w 0, chart_zero]

lemma translate_chart (v : Fin n → R) :
    ∃ M : GL (Fin (n+1)) R, ∀ w, M • chart w = chart (v+w) := by
  obtain ⟨M, h⟩ := unit_column (v := vecCons 1 v) 0 (by simp)
  refine ⟨M, fun w => ?_⟩
  rw [chart, chart, smul_mk, h]
  congr 1
  funext i
  cases i using Fin.cases <;>
    simp [mulVec, dotProduct, Fin.sum_univ_succ, updateCol_ne, one_apply,
      (Fin.succ_ne_zero _).symm]

lemma sep_chart (v w : Fin (n+1) → R) (h : Good (mk (v - w))) :
    Sep (chart v) (chart w) := by
  rw [← tail_chart, ← sep_axis, ← chart_zero] at h
  obtain ⟨M, hM⟩ := translate_chart w
  have := (h.smul M).symm
  rwa [hM, hM, add_zero, add_sub_cancel] at this

/-- `scale` by units comes from GL, so preserves goodness. -/
lemma Good.scale_unit {x : Ray (n+1) R} (h : Good x) (a : Rˣ) :
    Good (scale (a:R) x) := by
  convert h.smul (Tor.diagonal R _ (vecCons a 1)) using 1
  obtain ⟨v, rfl⟩ := mk_surjective x
  rw [scale_mk, smul_mk, Tor.diagonal_val]
  congr 1
  funext i
  rw [mulVec_diagonal]
  cases i using Fin.cases <;> simp [vecTail]

lemma scale_chart (a : Rˣ) (v : Fin n → R) :
    scale (a:R) (chart v) = chart ((↑a⁻¹:R) • v) := by
  rw [chart, scale_mk, tail_cons, cons_val_zero, mul_one, chart]
  refine (eq_mk_iff ..).mpr ⟨a, ?_⟩
  funext i
  cases i using Fin.cases <;> simp

/-! ## Standard chart cover by chart and locus separated from axis -/

lemma cover {x : Ray (n+2) R} (h : Good x) (p : Ideal R) (hp : p.IsPrime) :
    ∃ a ∉ p, ∀ ⦃S : CommRingCat.{0}⦄ (f : R ⟶ S), IsUnit (f a) →
      (∃ v, chart v = map f x) ∨ Good (map f x).tail := by
  obtain ⟨v, rfl, i, hi⟩ := h.local_rep p hp
  refine ⟨_, hi, fun S f hf => ?_⟩
  rw [map_mk, tail_mk]
  cases i using Fin.cases with
  | zero => exact .inl (in_chart _ hf)
  | succ j => exact .inr (good_of_unit j hf)

end Ray

/-! ## The spaces -/

namespace Lines

/-- Ordered configurations of basis rays (rank n). -/
@[implicit_reducible]
def Config (n : ℕ) : RingSpace where
  obj R := {x : Fin n → Ray n R // Ray.Frame x}
  map f := ↾fun x => ⟨_, x.2.map f⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (funext fun _ => Ray.map_id _)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (funext fun _ => Ray.map_comp f g _)

/-- Rays appearing in configurations (rank n+1). -/
@[implicit_reducible]
def Line (n : ℕ) : RingSpace where
  obj R := {x : Ray (n+1) R // x.Good}
  map f := ↾fun x => ⟨_, x.2.map f⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (Ray.map_id _)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (Ray.map_comp f g _)

/-- Pairs appearing (rank n+2). -/
def twinSub (n : ℕ) : Subfunctor (Line (n+1) ×ₚ Line (n+1)) where
  obj _ := {x | Ray.Sep x.1.val x.2.val}
  map f _ h := Ray.Sep.map h f

@[implicit_reducible]
def Twin (n : ℕ) : RingSpace := (twinSub n).toFunctor

/-- Rays paired with axis (rank n+2). -/
@[implicit_reducible]
def Far (n : ℕ) : RingSpace where
  obj R := {x : Ray (n+2) R // x.tail.Good}
  map f := ↾fun x => ⟨Ray.map f x.1, by rw [← Ray.map_tail]; exact x.2.map f⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (Ray.map_id _)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (Ray.map_comp f g _)

lemma sep (x : (Twin n).obj R) : Ray.Sep x.1.1.val x.1.2.val := x.2

def twin (n : ℕ) : Twin n ⟶ Line (n+1) ×ₚ Line (n+1) := (twinSub n).ι

def left (n : ℕ) : Twin n ⟶ Line (n+1) := twin n ≫ p1 _ _
def right (n : ℕ) : Twin n ⟶ Line (n+1) := twin n ≫ p2 _ _

lemma far_sep (x : (Far n).obj R) : Ray.Sep (Ray.axis _ R) x.1 :=
  (Ray.sep_axis _).mpr x.2

def far (n : ℕ) : Far n ⟶ Line (n+1) :=
  hom (fun _ x => ⟨x.1, (far_sep x).right⟩) (by intros; rfl)

def slot (i : Fin (n+1)) : Config (n+1) ⟶ Line n :=
  hom (fun _ x => ⟨x.1 i, x.2.good i⟩) (by intros; rfl)

def first (n : ℕ) : Config (n+1) ⟶ Line n := slot 0

def two (n : ℕ) : Config (n+2) ⟶ Twin n :=
  hom (fun _ x => ⟨((slot 0).app _ x, (slot (Fin.succ 0)).app _ x), x.2.sep⟩)
    (by intros; rfl)

/-- Left action of permutations. -/
def reord (σ : Perm (Fin n)) : Config n ⟶ Config n :=
  hom (fun _ x => ⟨_, x.2.perm σ⁻¹⟩) (by intros; rfl)

lemma reord_one (n : ℕ) : reord (1 : Perm (Fin n)) = 𝟙 _ := rfl

lemma reord_mul (σ τ : Perm (Fin n)) : reord (σ*τ) = reord τ ≫ reord σ := rfl

/-- Constant axis map. -/
def base (X : RingSpace) (n : ℕ) : X ⟶ Line n :=
  hom (fun R _ => ⟨Ray.axis n R, Ray.axis_good⟩)
    (fun _ _ f _ => Subtype.ext (Ray.map_axis f).symm)

instance : Unique ((Line 0).obj R) where
  default := ⟨_, Ray.axis_good⟩
  uniq x := Subtype.ext (Ray.eq_axis x.2)

end Lines
end OAI.NumberTheory.Transcendence.MixedTate.DAK
