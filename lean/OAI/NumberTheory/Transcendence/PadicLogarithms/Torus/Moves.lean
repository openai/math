module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Padic
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic

/-!
# The arithmetic moves on a torus

This file defines the mobile world used in the proof of the torus specification.
One kernel per coordinate; the joint register threads through their blocks by
matrix multiplication. The Betti frames are translations, as are the moves
(before taking formal linear combinations). We prove the Galois remarking
and the p-adic bridge to the split world.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Mobile Matrix Kernel

section Products

variable {I R S : Type} [Fintype I]

/-- Ordered product, for slot coordinates. -/
def run [Monoid R] (x : I → R) : R :=
  (Finset.univ.toList.map x).prod

theorem run_rel [Monoid R] [Monoid S] (r : R → S → Prop)
    (hr : r 1 1) (hm : ∀ a b c d, r a c → r b d → r (a*b) (c*d))
    {x : I → R} {y : I → S} (h : ∀ i, r (x i) (y i)) :
    r (run x) (run y) := by
  unfold run
  induction (Finset.univ.toList : List I) with
  | nil => simpa
  | cons i _ ih => simpa using hm _ _ _ _ (h i) ih

theorem run_property [Monoid R] (r : R → Prop)
    (hr : r 1) (hm : ∀ a b, r a → r b → r (a*b)) {x : I → R} (h : ∀ i, r (x i)) :
    r (run x) :=
  run_rel (y := x) (fun a _ => r a) hr (fun a b _ _ => hm a b) h

theorem run_eq_prod [CommMonoid R] (x : I → R) : run x = ∏ i, x i := by
  exact Finset.prod_map_toList _ x

theorem commute_run [Monoid R] {a : R} {x : I → R} (h : ∀ i, Commute a (x i)) :
    Commute a (run x) :=
  run_property _ (Commute.one_right _) (fun _ _ => Commute.mul_right) h

theorem run_mul [Monoid R] {x y : I → R} (h : ∀ i j, Commute (x i) (y j)) :
    run (fun i => x i * y i) = run x * run y := by
  unfold run
  induction (Finset.univ.toList : List I) with
  | nil => simp
  | cons i l ih =>
    have hc : Commute (y i) (l.map x).prod := by
      apply Commute.list_prod_right
      intro a ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
      exact (h j i).symm
    simp only [List.map_cons, List.prod_cons, ih, mul_assoc]
    rw [hc.left_comm]

theorem run_smul [CommSemiring R] [Semiring S] [Algebra R S] (x : I → R) (y : I → S) :
    run (fun i => x i • y i) = (∏ i, x i) • run y := by
  rw [← run_eq_prod]
  unfold run
  induction (Finset.univ.toList : List I) with
  | nil => simp
  | cons => simp only [List.map_cons, List.prod_cons, *, smul_mul_smul_comm]

end Products

/-! ### Slot threading -/

section Blocks

variable {I J Z R : Type}

/-- Matrix as an array of blocks. -/
abbrev Blocks (J Z R : Type) := J → J → Matrix Z Z R
abbrev Big (J Z R : Type) := Matrix (J × Z) (J × Z) R

def flat (A : Blocks J Z R) : Big J Z R :=
  .of fun i j => A i.1 j.1 i.2 j.2

def part (A : Big J Z R) (i j : J) : Matrix Z Z R :=
  .of fun x y => A (i,x) (j,y)

@[simp] theorem part_flat (A : Blocks J Z R) (i j : J) :
    part (flat A) i j = A i j := rfl

theorem part_ext {A B : Big J Z R} (h : ∀ i j, part A i j = part B i j) : A = B :=
  Matrix.ext fun i j => congrArg (fun M => M i.2 j.2) (h i.1 j.1)

open scoped Kronecker

variable [Semiring R]

theorem part_mul [Fintype J] [Fintype Z] (A B : Big J Z R) (i j : J) :
    part (A * B) i j = ∑ k, part A i k * part B k j := by
  ext
  simp [part, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem part_kronecker_one [DecidableEq J] (M : Matrix Z Z R) (i j : J) :
    part ((1 : Matrix J J R) ⊗ₖ M) i j = if i = j then M else 0 := by
  by_cases h : i = j <;> ext <;> simp [part, h]

theorem part_kron_mul [DecidableEq J] [Fintype J] [Fintype Z]
    (M : Matrix Z Z R) (A : Big J Z R) (i j : J) :
    part (((1 : Matrix J J R) ⊗ₖ M) * A) i j = M * part A i j := by
  simp [part_mul, part_kronecker_one, ite_mul]

theorem part_mul_kron [DecidableEq J] [Fintype J] [Fintype Z]
    (M : Matrix Z Z R) (A : Big J Z R) (i j : J) :
    part (A * ((1 : Matrix J J R) ⊗ₖ M)) i j = part A i j * M := by
  simp [part_mul, part_kronecker_one, mul_ite]

variable [Fintype Z] [DecidableEq Z] [Fintype I]

/-- Thread the register through a block matrix at each coordinate. -/
def thread (x : I → Blocks J Z R) : Big (I → J) Z R :=
  flat fun j k => run fun i => x i (j i) (k i)

theorem part_thread (x : I → Blocks J Z R) (j k : I → J) :
    part (thread x) j k = run fun i => x i (j i) (k i) := rfl

theorem map_thread {S : Type} [Semiring S] (f : R →+* S)
    {x : I → Blocks J Z R} {y : I → Blocks J Z S}
    (h : ∀ i j k, (x i j k).map f = y i j k) :
    (thread x).map f = thread y := by
  refine part_ext fun j k => ?_
  change (part (thread x) j k).map f = _
  rw [part_thread, part_thread]
  apply run_rel (fun (a : Matrix Z Z R) b => a.map f = b)
  · simp
  · rintro a b _ _ rfl rfl
    exact Matrix.map_mul
  · exact fun i => h i _ _

end Blocks

variable {K : IntermediateField ℚ ℂ} {I B : Type} [Fintype B] [DecidableEq B]
  {n m : ℕ}

/-! ### Register translations -/

section

variable (A : AffRep I B) (c : Config) {R S : Type} [CommRing R] [CommRing S]

def shiftReg (x : I → R) : Matrix (Joint B c) (Joint B c) R :=
  registerMat c (A.mat 1 x)

theorem reg_zero : shiftReg A c (0 : I → R) = 1 := by
  simp [shiftReg, registerMat]

theorem reg_add (x y : I → R) :
    shiftReg A c (x+y) = shiftReg A c x * shiftReg A c y := by
  unfold shiftReg registerMat
  rw [← PolyAction.affMat_mul_linear, fromBlocks_multiply, A.mul_mat]
  simp

theorem map_reg (f : R →+* S) (x : I → R) :
    (shiftReg A c x).map f = shiftReg A c (f ∘ x) := by
  unfold shiftReg registerMat
  rw [PolyAction.map_affMat_linear, fromBlocks_map, A.map_mat]
  simp [Function.comp_def]

theorem reg_commute (x y : I → R) : Commute (shiftReg A c x) (shiftReg A c y) := by
  unfold Commute SemiconjBy
  rw [← reg_add, ← reg_add, add_comm]

variable [DecidableEq I]

def flow (i : I) : Flow (Joint B c) where
  step x := shiftReg A c (Pi.single i x)
  step_zero := by simp [reg_zero]
  step_add x y := by rw [Pi.single_add, reg_add]
  map_step f x := by
    rw [map_reg]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]

theorem run_step [Fintype I] (x : I → R) :
    (run fun i => (flow A c i).step (x i)) = shiftReg A c x := by
  suffices ∀ l : List I,
      (l.map fun i => (flow A c i).step (x i)).prod =
      shiftReg A c ((l.map fun i => Pi.single i (x i)).sum) by
    rw [run, this, Finset.sum_map_toList, Finset.univ_sum_single]
  intro l
  induction l with
  | nil => simp [reg_zero]
  | cons _ _ ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, reg_add]
    rfl

end

/-! ### Crossing data -/

section

/-- Use a vector (of logarithms or remarking shifts) at base, zero at probe. -/
def vertex {R : Type} [Zero R] (x : I → R) (v : Bool) : I → R :=
  if v then 0 else x

/-- Difference along the move out of `v`. -/
def edge {R : Type} [Neg R] (x : I → R) (v : Bool) : I → R :=
  if v then x else -x

theorem edge_sub {R : Type} [AddGroup R] (x : I → R) (v : Bool) :
    edge x v = vertex x (!v) - vertex x v := by
  cases v <;> simp [vertex, edge]

variable (L : LogData K I)

def alpha (v : Bool) (i : I) : qbar := if v then L.alpha i else (L.alpha i)⁻¹

def beta (n : ℕ) (v : Bool) (i : I) : qbar := if v then L.root n i else (L.root n i)⁻¹

def twist (v : Bool) (i : I) (j k : ZMod n) : qbar :=
  beta L n v i * tateChar n (j-k)

theorem ref_alpha (v : Bool) (i : I) :
    refHom (alpha L v i) = Complex.exp (edge L.ell v i) := by
  cases v <;> simp [alpha, edge, Complex.exp_neg, refHom]

theorem ref_beta (n : ℕ) (v : Bool) (i : I) :
    refHom (beta L n v i) = Complex.exp (edge L.ell v i / n) := by
  cases v <;> simp [beta, edge, LogData.coe_root, neg_div, Complex.exp_neg, refHom]

theorem twist_pow [NeZero n] (v : Bool) (i : I) (j k : ZMod n) :
    twist L v i j k ^ n = alpha L v i := by
  rw [twist, mul_pow, tateChar_pow, mul_one]
  cases v <;> simp [alpha, beta]

theorem gal_alpha (σ : GK K) (v : Bool) (i : I) :
    (σ : GQ) (alpha L v i) = alpha L v i := by
  cases v <;> simp [alpha]

theorem gal_beta (σ : GK K) (n : ℕ) (v : Bool) (i : I) :
    (σ : GQ) (beta L n v i) =
      beta L n v i * tateChar n (edge (L.kum n σ) v i) := by
  cases v <;> simp [beta, LogData.gal_root, edge, mul_comm, AddChar.map_neg_eq_inv]

@[simp] theorem zero_alpha (K : IntermediateField ℚ ℂ) (v : Bool) (i : I) :
    alpha (LogData.zero K I) v i = 1 := by simp [alpha]

@[simp] theorem zero_beta (K : IntermediateField ℚ ℂ) (n : ℕ) (v : Bool) (i : I) :
    beta (LogData.zero K I) n v i = 1 := by simp [beta]

end

/-! ### World -/

abbrev Slot (n m : ℕ) := ZMod n × Fin m
abbrev Pos (I : Type) (n m : ℕ) := I → Slot n m

def mark (j : Pos I n m) : I → ZMod n := fun i => (j i).1

/-- Tunables of the torus simulation. `d` will clear denominators of α⁻¹. -/
structure Model (A : AffRep I B) (L : LogData K I) (c : Config) (m : ℕ) where
  t : ℕ
  d : ℕ
  H : ℝ

variable {A : AffRep I B} {L : LogData K I} {c : Config}

namespace Model

variable (M : Model A L c m) {R : Type} [Field R] [CharZero R]

def factor : ℕ := scale c.n m M.t (Fintype.card (Joint B c)) M.d

theorem factor_pos [NeZero c.n] (hd : 0 < M.d) : 0 < M.factor :=
  scale_pos (NeZero.pos _) hd ..

abbrev Param := Bool × B × I × Fin M.t

def Q (u : M.Param → R) (v : Bool) (a : B) (i : I) : Polynomial R :=
  param M.factor fun j => u (v, a, i, j)

theorem exists_Q (hf : 0 < M.factor) (P : Bool → B → I → Polynomial R)
    (h : ∀ v a i, (P v a i).natDegree < M.t) :
    ∃ u, ∀ v a i, M.Q u v a i = P v a i := by
  choose p hp using fun v a i => exists_param hf (h v a i)
  exact ⟨fun (v,a,i,j) => p v a i j, hp⟩

variable [DecidableEq I]

def oneMove (σ : qbar →+* R) (u : M.Param → R) (v : Bool) (a : B) (i : I) :
    Blocks (Slot c.n m) (Joint B c) R := fun j k =>
  block (flow A c i) c.n (σ (alpha L v i)) (M.Q u v a i)
    (σ (twist L v i j.1 k.1)) j.2 k.2

theorem oneMove_commute (x : I → R) (σ : qbar →+* R) (u : M.Param → R)
    (v : Bool) (a : B) (i : I) (j k : Slot c.n m) :
    Commute (shiftReg A c x) (M.oneMove σ u v a i j k) :=
  Kernel.block_commute _ (fun _ => reg_commute ..) ..

variable [Fintype I]

def world : World B c (Pos I c.n m) where
  P v := A.gl tatePeriodUnit (vertex L.ell v)
  r := A.reader
  handle _ j := A.gl 1 (mark j)
  Param := M.Param
  move v a := thread fun i j k =>
    symbolic (flow A c i) c.n M.factor (alpha L v i) (fun l => (v,a,i,l))
      (twist L v i j.1 k.1) j.2 k.2
  H := M.H

theorem atPlace (σ : qbar →+* R) (u : M.Param → R) (v : Bool) (a : B) :
    M.world.atPlace σ u v a = thread (M.oneMove σ u v a) := by
  simp only [World.atPlace, world]
  apply map_thread
  exact fun i j k => eval_symbolic ..

theorem reg_commute_part (x : I → R) (σ : qbar →+* R) (u : M.Param → R) (v : Bool) (a : B)
    (j k : Pos I c.n m) :
    Commute (shiftReg A c x) (part (M.world.atPlace σ u v a) j k) := by
  rw [M.atPlace, part_thread]
  exact commute_run (fun i => M.oneMove_commute ..)

end Model

/-! ### Reindexing -/

section

variable (d : (ZMod n)ˣ)

def rot (b : ZMod n) : Equiv.Perm (Slot n m) where
  toFun j := (b + d * j.1, j.2)
  invFun j := ((d⁻¹).val * (j.1 - b), j.2)
  left_inv _ := by simp
  right_inv _ := by simp

def rotate (b : I → ZMod n) : Equiv.Perm (Pos I n m) :=
  Equiv.piCongrRight fun i => rot d (b i)

theorem mark_rotate (b : I → ZMod n) (j : Pos I n m) :
    mark (rotate d b j) = b + d.val • mark j := rfl

theorem rotate_symm (b : I → ZMod n) :
    (rotate 1 b : Equiv.Perm (Pos I n m)).symm = rotate 1 (-b) := by
  refine Equiv.ext fun j => funext fun i => Prod.ext ?_ rfl
  change (1⁻¹ : (ZMod n)ˣ).val * ((j i).1 - b i) = -b i + 1 * (j i).1
  simp [sub_eq_add_neg, add_comm]

/-- Affine reindexing in crossing data, vector shift only at base. -/
def relabel (b : I → ZMod n) (v : Bool) := rotate (m := m) d (vertex b v)

def newSlot (b : I → ZMod n) (v : Bool) (i : I) := rot (m := m) d (vertex b v i)

theorem twist_new (L : LogData K I) (b : I → ZMod n) (v : Bool) (i : I) (j k : Slot n m) :
    twist L v i (newSlot d b (!v) i j).1 (newSlot d b v i k).1 =
    beta L n v i * tateChar n (edge b v i) * tateChar n (d * (j.1 - k.1)) := by
  rw [twist, mul_assoc, ← AddChar.map_add_eq_mul, edge_sub]
  congr 2
  change vertex b (!v) i + d * j.1 - (vertex b v i + d * k.1) = _
  rw [Pi.sub_apply]; ring

theorem twist_gal (L : LogData K I) (σ : GK K) (v : Bool) (i : I) (j k : ZMod n) :
    (σ : GQ) (twist L v i j k) =
    beta L n v i * tateChar n (edge (L.kum n σ) v i) * tateChar n (modCyc n σ * (j - k)) := by
  rw [twist, map_mul, gal_beta, gal_tateChar]

omit [DecidableEq B] in
theorem part_reindexed {J R : Type} (p : Bool → Equiv.Perm J) (v : Bool)
    (M : Big J (Joint B c) R) (i j : J) :
    part (reindexed p v M) i j = part M (p (!v) i) (p v j) := rfl

end

namespace Model

variable [DecidableEq I] (M : Model A L c m)

theorem handleMatch [Fintype I] {L' : LogData K I} (M' : Model A L' c m)
    (d : (ZMod c.n)ˣ) (b : I → ZMod c.n) :
    HandleMatch M.world M'.world (A.gl d b) (relabel d b) := by
  refine ⟨A.gl d 0, A.gl d 0, ?_, ?_, A.read_mat _⟩
  all_goals simp [world, AffRep.mul_gl, relabel, mark_rotate, vertex]

theorem remarks_one (σ : GK K) (u : M.Param → ℂ) (v : Bool) (a : B) (i : I)
    (j k : Slot c.n m) :
    let p := newSlot (m := m) (modCyc c.n σ) (L.kum c.n σ)
    M.oneMove (conjHom σ) u v a i j k = M.oneMove refHom u v a i (p (!v) i j) (p v i k) := by
  simp only [oneMove, conjHom, RingHom.comp_apply, twist_new]
  rw [show ⇑((σ : GQ).toRingEquiv.toRingHom) = ⇑(σ : GQ) from rfl, twist_gal, gal_alpha]
  rfl

theorem remarks [Fintype I] (σ : GK K) :
    M.world.Remarks σ (A.gal L c.n σ) := by
  rw [AffRep.gal_apply]
  refine ⟨_, M.handleMatch M _ _, fun u hu => ⟨u, hu, fun v a => part_ext fun j k => ?_⟩⟩
  erw [part_reindexed, M.atPlace, M.atPlace, part_thread, part_thread]
  exact congrArg run (funext fun i => M.remarks_one ..)

end Model

/-! ### Nonarchimedean integrality -/

section

variable {R Z : Type} [Fintype Z] [DecidableEq Z] [NormedField R] [IsUltrametricDist R]

theorem run_pCong [Fintype I] {x y : I → Matrix Z Z R} {t : ℕ}
    (h : ∀ i, PCong.Mat t (x i) (y i)) : PCong.Mat t (run x) (run y) :=
  run_rel _ (PCong.Mat.refl (by simp [Matrix.one_apply]; intros; split <;> simp))
    (fun _ _ _ _ => PCong.Mat.mul) h

theorem integral_reg (A : AffRep I B) (c : Config) {x : I → R} (hx : UnitBound x)
    (i j : Joint B c) :
    ‖shiftReg A c x i j‖ ≤ 1 := by
  let y : I → integers R := fun k => ⟨x k, hx k⟩
  change shiftReg A c ((integers R).subtype ∘ y) i j ∈ integers R
  rw [← map_reg]
  exact (shiftReg A c y i j).property

theorem integral_mat (A : AffRep I B) {x : I → R} (hx : UnitBound x) (i j : B) :
    ‖A.mat 1 x i j‖ ≤ 1 := by
  let y : I → integers R := fun k => ⟨x k, hx k⟩
  have h := A.map_mat_apply (integers R).subtype 1 y i j
  rw [map_one] at h
  change _ = A.mat 1 x i j at h
  rw [← h]
  exact (A.mat 1 y i j).property

theorem integral_gl (A : AffRep I B) {x : I → R} (hx : UnitBound x)
    {h : ℝ} (hh : 0 ≤ h) : GLBound h (A.gl 1 x) := by
  have h' := Real.one_le_exp hh
  constructor
  · exact fun _ _ => (integral_mat _ hx ..).trans h'
  · rw [A.inv_gl, inv_one, Units.val_one, one_smul]
    have hx' : UnitBound (-x) := fun i => (norm_neg _).trans_le (hx i)
    exact fun _ _ => (integral_mat _ hx' ..).trans h'

theorem Model.integral [DecidableEq I] [Fintype I] [CharZero R] [NeZero c.n]
    (M : Model A L c m) (σ : qbar →+* R) {u : M.Param → R} (hu : UnitBound u)
    (v : Bool) (a : B)
    (h : ∀ i, Cleared (integers R) M.d (σ (alpha L v i))⁻¹) :
    MatrixApprox.MatSmall 0 (M.world.atPlace σ u v a) := by
  rintro ⟨j,j'⟩ ⟨k,k'⟩
  change ‖part (M.world.atPlace σ u v a) j k j' k'‖ ≤ _
  rw [Real.exp_zero, M.atPlace, part_thread]
  let x (i : I) := M.oneMove σ u v a i (j i) (k i)
  have hx (i : I) : PCong.Mat 0 (x i) (x i) := by
    refine PCong.Mat.refl ?_
    exact Kernel.block_mem _ of_pow_mem_integers (fun _ => hu _) (h i)
      (by rw [← map_pow, twist_pow]) _ _
  exact (run_pCong hx j' k').1

end

/-! ### Splitting at a prime -/

namespace Split

open PBridge
open NormedSpace (exp)

variable {p : ℕ} [Fact p.Prime]

section
variable (s : L.Split p n) (σ : GK K)

def inc : qbar →+* ℂ_[p] := s.tau.comp (σ : GQ).toRingEquiv.toRingHom

def delta : I → ZMod n := s.shift + L.kum n σ

theorem ell_small (i : I) : Small (s.ell i) := Small.of_bound (s.small i).le

theorem edge_small (v : Bool) (i : I) : Small (edge s.ell v i) := by
  cases v
  · exact (ell_small ..).neg
  · exact ell_small ..

include s in
theorem n_unit : ‖(n : ℂ_[p])⁻¹‖ ≤ 1 := by
  rw [norm_inv, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff.mpr s.coprime.symm, inv_one]

theorem inc_alpha (v : Bool) (i : I) :
    inc s σ (alpha L v i) = exp (edge s.ell v i) := by
  change s.tau ((σ : GQ) _) = _
  rw [gal_alpha]
  cases v <;> simp [alpha, edge, (ell_small s i).exp_neg, s.exp_ell]

theorem beta_eq (v : Bool) (i : I) :
    s.tau (beta L n v i) =
      exp (edge s.ell v i / n) * s.tau (tateChar n (edge s.shift v i)) := by
  have h : PBridge.Small (s.ell i / (n : ℂ_[p])) := by
    rw [div_eq_mul_inv]
    exact (ell_small s i).mul_right (n_unit s)
  cases v <;> simp [edge, beta, s.root, neg_div, h.exp_neg, AddChar.map_neg_eq_inv, mul_comm]

def new := newSlot (m := m) (modCyc n σ) (delta s σ)

def relab := relabel (m := m) (modCyc n σ) (delta s σ)

theorem inc_twist (v : Bool) (i : I) (j k : Slot n m) :
    inc s σ (twist L v i j.1 k.1) =
      s.tau (twist (LogData.zero K I) v i (new s σ (!v) i j).1 (new s σ v i k).1)
      * exp (edge s.ell v i / n) := by
  have he : edge (delta s σ) v i = edge s.shift v i + edge (L.kum n σ) v i := by
    cases v <;> simp [edge, delta, add_comm]
  change s.tau ((σ : GQ) _) = _
  unfold new
  rw [twist_gal, twist_new, zero_beta, one_mul, he, AddChar.map_add_eq_mul]
  simp only [map_mul, beta_eq]
  ac_rfl

def splitGauge (v : Bool) : I → ℂ_[p] := -(vertex s.ell v)

theorem splitGauge_bound (v : Bool) : UnitBound (splitGauge s v) := by
  intro i
  cases v
  · exact (ell_small s i).neg.le_one
  · simp [splitGauge, vertex]

theorem splitGauge_step (v : Bool) :
    splitGauge s (!v) = splitGauge s v + -edge s.ell v := by
  rw [edge_sub, splitGauge, splitGauge]
  abel

end

variable (s : L.Split p c.n) (σ : GK K)

def Target (M : Model A L c m) (N : Model A (LogData.zero K I) c m)
    (t : ℕ) (u : M.Param → ℂ_[p]) (u' : N.Param → ℂ_[p]) : Prop :=
  ∀ v a i, N.Q u' v a i = expPoly t (-edge s.ell v i) * M.Q u v a i

variable {M : Model A L c m} {N : Model A (LogData.zero K I) c m}
  {t : ℕ} [NeZero c.n]

theorem exists_target (ht : 0 < t) (hM : 0 < M.t) (hd : 0 < N.d) (h : t + M.t ≤ N.t)
    (u : M.Param → ℂ_[p]) :
    ∃ u', Target s M N t u u' := by
  apply N.exists_Q (N.factor_pos hd)
  intro v a i
  refine (Polynomial.natDegree_mul_le.trans_lt ?_).trans_le h
  exact Nat.add_lt_add (natDegree_pref _ ht) (natDegree_param _ hM _)

variable [DecidableEq I] {s : L.Split p c.n} {u : M.Param → ℂ_[p]} {u' : N.Param → ℂ_[p]}

theorem split_one (hu : UnitBound u) (h : Target s M N t u u')
    (v : Bool) (a : B) (i : I) (j k : Slot c.n m) :
    PCong.Mat t
      ((flow A c i).step (-edge s.ell v i) * M.oneMove (inc s σ) u v a i j k)
      (N.oneMove s.tau u' v a i (new s σ (!v) i j) (new s σ v i k)) := by
  rw [Model.oneMove, Model.oneMove, inc_alpha, zero_alpha, map_one, h]
  exact split_block (T := M.t) _ (n_unit s) (edge_small s v i) M.d t
    (fun _ => hu _) (inc_twist s σ v i j k)
    (by rw [← map_pow, twist_pow, inc_alpha]) j.2 k.2

variable [Fintype I]

theorem split_run (hu : UnitBound u) (h : Target s M N t u u')
    (v : Bool) (a : B) (j k : Pos I c.n m) :
    PCong.Mat t
      (shiftReg A c (-edge s.ell v) * part (M.world.atPlace (inc s σ) u v a) j k)
      (part (N.world.atPlace s.tau u' v a) (relab s σ (!v) j) (relab s σ v k)) := by
  rw [M.atPlace, N.atPlace, part_thread, part_thread, ← run_step, ← run_mul]
  · exact run_pCong fun i => split_one σ hu h v a i (j i) (k i)
  · exact fun _ _ => M.oneMove_commute ..

theorem split_with_gauge (hu : UnitBound u) (h : Target s M N t u u')
    (v : Bool) (a : B) (j k : Pos I c.n m) :
    PCong.Mat t
      (shiftReg A c (splitGauge s (!v)) * part (M.world.atPlace (inc s σ) u v a) j k)
      (part (reindexed (relab s σ) v (N.world.atPlace s.tau u' v a)) j k *
        shiftReg A c (splitGauge s v)) := by
  rw [splitGauge_step, reg_add, mul_assoc, part_reindexed, ← (N.reg_commute_part ..).eq]
  exact PCong.Mat.mul (PCong.Mat.refl (integral_reg A c (splitGauge_bound s v)))
    (split_run σ hu h v a j k)

end Split

open Split MatrixApprox

theorem small_parts {R J Z : Type} [Norm R] {t : ℝ} {M : Big J Z R}
    (h : ∀ j k, MatSmall t (part M j k)) : MatSmall t M := fun _ _ => h ..

theorem part_sub {R J Z : Type} [Sub R] (M N : Big J Z R) (j k : J) :
    part (M - N) j k = part M j k - part N j k := rfl

theorem Model.splits [NeZero c.n] [Fintype I] [DecidableEq I]
    (M : Model A L c m) (N : Model A (LogData.zero K I) c m)
    {t : ℕ} (ht : 0 < t) (hM : 0 < M.t) (hd : 0 < N.d) (h : t + M.t ≤ N.t)
    (hℓ : 0 ≤ c.ℓ) (hp : c.stepPrec M.H ≤ t) :
    Splits A L M.world N.world := by
  intro p _ s σ
  have he : (fun v : Bool => if v then 1 else A.gl 1 (-s.ell)) =
      fun v => A.gl 1 (splitGauge s v) := by
    funext v
    cases v <;> simp [splitGauge, vertex]
  rw [he, AffRep.gal_apply, A.mul_gl, one_mul, Units.val_one, one_smul]
  refine ⟨fun v => integral_gl A (splitGauge_bound s v) hℓ, ?_, relab s σ,
    M.handleMatch N _ (delta s σ), fun u hu => ?_⟩
  · simp [splitGauge, vertex, world]
  obtain ⟨u',hu'⟩ := exists_target s ht hM hd h u
  refine ⟨u', fun v a => small_parts fun j k => ?_⟩
  rw [part_sub, part_kron_mul, part_mul_kron]
  intro z z'
  rw [Matrix.sub_apply]
  exact (split_with_gauge σ hu hu' v a j k z z').2.trans (Real.exp_le_exp.mpr (neg_le_neg hp))

/-! ### Betti paths and ideal action -/

def periodShift (l : ℂ) (b : ℤ) : ℂ := l + tatePeriod * b

theorem exp_periodShift (l : ℂ) (b : ℤ) :
    Complex.exp (periodShift l b) = Complex.exp l := by
  rw [periodShift, Complex.exp_add, mul_comm tatePeriod, Complex.exp_int_mul, exp_tatePeriod,
      one_zpow, mul_one]

def path (A : AffRep I B) (b : I → ℤ) : GL B ℤ := A.gl 1 b

theorem path_inv (A : AffRep I B) (b : I → ℤ) :
    (path A b)⁻¹ = path A (-b) := by simp [path, A.inv_gl]

theorem cast_path (A : AffRep I B) (b : I → ℤ) (R : Type) [CommRing R] :
    glCast R (path A b) = A.gl 1 (fun i => (b i : R)) := by
  rw [glCast, path, A.map_gl, map_one]
  rfl

def jump (m n : ℕ) (b : I → ℤ) : Equiv.Perm (Pos I n m) :=
  rotate 1 (fun i => b i)

theorem jump_symm (b : I → ℤ) : (jump m n b).symm = jump m n (-b) := by
  simp [jump, rotate_symm]
  rfl

variable {Z : Type} [Fintype Z] [DecidableEq Z]

def pureSlot (F : Flow Z) (l : ℂ) (b : ℤ) : Blocks (Slot n m) Z ℂ := fun j k =>
  (if j = rot 1 b k then (1:ℂ) else 0) • F.step (periodShift l b)

def localSlot (F : Flow Z) (l : ℂ) (r : ZMod n → ℤ) (U : Matrix (Slot n m) (Slot n m) ℂ) :
    Blocks (Slot n m) Z ℂ := fun j k =>
  U j k • F.step (periodShift l (r j.1 - r k.1))

def coherent (r : ZMod n → ℤ) (U : Matrix (Slot n m) (Slot n m) ℂ) : Prop :=
  ∀ j k, U j k ≠ 0 → (r j.1 : ZMod n) - r k.1 = j.1 - k.1

def frame (A : AffRep I B) (r : ZMod n → ℤ) (_ : Bool) (j : Pos I n m) : GL B ℤ :=
  path A (r ∘ mark j)

theorem frame_diff (A : AffRep I B) (r : ZMod n → ℤ) (v : Bool) (j k : Pos I n m) :
    frame A r (!v) j * (frame A r v k)⁻¹ = path A (r ∘ mark j - r ∘ mark k) := by
  rw [frame, frame, path_inv]
  simp [path, AffRep.mul_gl, sub_eq_add_neg]

namespace Model

variable [Fintype I] [DecidableEq I] (M : Model A L c m)

theorem path_handle (b : I → ℤ) (j : Pos I c.n m) :
    M.world.handle true (jump m c.n b j) =
      glCast _ (path A b) * M.world.handle false j := by
  rw [cast_path]
  simp [world, jump, mark_rotate, AffRep.mul_gl]

theorem action (v : Bool) (b : I → ℤ) :
    M.world.action v (path A b) =
      A.gl 1 (fun i => periodShift (edge L.ell v i) (b i)) := by
  rw [World.action, cast_path, mul_inv_eq_iff_eq_mul]
  simp only [world, A.mul_gl, mul_one, one_mul, Units.val_one, one_smul,
    val_tatePeriodUnit, edge_sub]
  congr 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, periodShift, Pi.sub_apply]
  abel

theorem path_reg (v : Bool) (b : I → ℤ) :
    registerMat c (M.world.action v (path A b)).val =
      run (fun i => (flow A c i).step (periodShift (edge L.ell v i) (b i))) := by
  rw [M.action, run_step]
  rfl

theorem ideal (v : Bool) (b : I → ℤ) :
    M.world.ideal v (path A b) (jump m c.n b) =
      thread (fun i => pureSlot (flow A c i) (edge L.ell v i) (b i)) := by
  refine part_ext fun j k => ?_
  rw [part_thread]
  unfold pureSlot
  rw [run_smul, ← M.path_reg]
  change _ = (∏ i, if j i = jump m c.n b k i then (1:ℂ) else 0) • _
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, forall_true_left, Finset.prod_const_one]
  simp only [← funext_iff]
  ext
  by_cases h : j = jump m c.n b k <;> simp [part, World.ideal, h]

theorem frames (v : Bool) (r : ZMod c.n → ℤ)
    (U : I → Matrix (Slot c.n m) (Slot c.n m) ℂ) (hU : ∀ i, coherent r (U i)) :
    ∃ V : Matrix (Pos I c.n m) (Pos I c.n m) ℂ,
    (∀ j k, V j k ≠ 0 →
      glCast _ (frame A r (!v) j * (frame A r v k)⁻¹) =
        M.world.handle (!v) j * (M.world.handle v k)⁻¹) ∧
    M.world.fromFrames v (frame A r) V =
      thread (fun i => localSlot (flow A c i) (edge L.ell v i) r (U i)) := by
  refine ⟨.of fun j k => ∏ i, U i (j i) (k i), ?_, ?_⟩
  · intro j k h
    rw [Matrix.of_apply, Finset.prod_ne_zero_iff] at h
    rw [frame_diff, cast_path]
    simp only [world, AffRep.inv_gl, AffRep.mul_gl, inv_one, mul_one, Units.val_one, one_smul]
    congr 1
    funext i
    rw [Pi.sub_apply, Int.cast_sub, ← sub_eq_add_neg, Pi.sub_apply]
    exact hU i _ _ (h i (Finset.mem_univ _))
  · refine part_ext fun j k => ?_
    rw [part_thread]
    unfold localSlot
    rw [run_smul]
    ext
    simp only [part, World.fromFrames, Matrix.of_apply, frame_diff, M.path_reg]
    rfl

end Model
end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
