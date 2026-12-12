module

public import OAI.NumberTheory.Transcendence.Mobile.Machine
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Span

/-!
# Algebra for mobile sensors

This file provides:
* blocks of matrices with pair indices; composition of matrices
  routed along a permutation on the first index
* the action of our instruction blocks on evaluation vectors
* functoriality of arithmetic programs under change of ring
* the gauge group and its action on programs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction

variable {R K : Type}

lemma ite_hMul {A B C : Type*} [HMul A B C] (p : Prop) [Decidable p] (a a' : A) (b : B) :
    (if p then a else a') * b = if p then a * b else a' * b := by split <;> rfl

lemma hMul_ite {A B C : Type*} [HMul A B C] (p : Prop) [Decidable p] (a : A) (b b' : B) :
    a * (if p then b else b') = if p then a * b else a * b' := by split <;> rfl

section Blocks
variable {I J L S U V W : Type}

def blk (A : Matrix (I × V) (J × U) R) (i : I) (j : J) : Matrix V U R :=
  A.submatrix (Prod.mk i) (Prod.mk j)

lemma blk_apply (A : Matrix (I × V) (J × U) R) (i j v u) :
    blk A i j v u = A (i,v) (j,u) := rfl

lemma blk_ext {A B : Matrix (I × V) (J × U) R}
    (h : ∀ i j, blk A i j = blk B i j) : A = B := by
  ext ⟨i,v⟩ ⟨j,u⟩
  exact congrFun (congrFun (h i j) v) u

section
variable [Semiring R]

lemma blk_mul [Fintype J] [Fintype V]
    (A : Matrix (I × W) (J × V) R) (B : Matrix (J × V) (L × U) R) (i k) :
    blk (A * B) i k = ∑ j, blk A i j * blk B j k := by
  ext w u
  rw [blk_apply, mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rfl

lemma blk_one [DecidableEq I] [DecidableEq U] (i j : I) :
    blk (1 : Matrix (I × U) (I × U) R) i j = if i = j then 1 else 0 := by
  ext
  by_cases h : i = j <;> simp [blk_apply, Matrix.one_apply, h]

lemma blk_kronecker (A : Matrix I J R) (B : Matrix V U R) (i j) :
    blk (A ⊗ₖ B) i j = A i j • B := rfl

lemma blk_routed [DecidableEq S] (p : Equiv.Perm S)
    (A : S → Matrix V U R) (i j) :
    blk (routed p A) i j = if i = p j then A j else 0 := by
  ext
  by_cases h : i = p j <;> simp [blk_apply, routed, h]

lemma blk_copied [DecidableEq S] (A : Matrix (I × V) (I × U) R) (i j : S × I) :
    blk (copied A) i j = if i.1 = j.1 then blk A i.2 j.2 else 0 := by
  ext
  by_cases h : i.1 = j.1 <;> simp [blk_apply, copied, h]

variable [DecidableEq S]

lemma kron_as_routed (A : Matrix V U R) :
    (1 : Matrix S S R) ⊗ₖ A = routed 1 (fun _ => A) := by
  apply blk_ext; intro i j
  rw [blk_kronecker, blk_routed]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma routed_one [DecidableEq U] :
    routed (1 : Equiv.Perm S) (fun _ => (1 : Matrix U U R)) = 1 := by
  apply blk_ext; intro i j
  rw [blk_routed, blk_one]
  rfl

variable [Fintype S] [Fintype V]

lemma blk_mul_routed
    (A : Matrix (I × W) (S × V) R)
    (p : Equiv.Perm S) (B : S → Matrix V U R) (i j) :
    blk (A * routed p B) i j = blk A i (p j) * B j := by
  simp [blk_mul, blk_routed, hMul_ite]

lemma blk_routed_mul
    (p : Equiv.Perm S) (A : S → Matrix W V R)
    (B : Matrix (S × V) (J × U) R) (i j) :
    blk (routed p A * B) (p i) j = A i * blk B i j := by
  simp [blk_mul, blk_routed, ite_hMul]

lemma routed_mul_routed (p q : Equiv.Perm S)
    (A : S → Matrix W V R) (B : S → Matrix V U R) :
    routed p A * routed q B = routed (p*q) (fun i => A (q i) * B i) := by
  apply blk_ext; intro i j
  simp [blk_mul_routed, blk_routed, ite_hMul]; rfl

end
end Blocks

variable {e : Layout} [CommRing R]

/-- Evaluation vector, with inputs grouped as register and memory. -/
def point (z : e.B → R) (μ : e.Memory → R) : e.MonIdx → R :=
  evalVec e.deg (Sum.elim z μ)

lemma evalVec_ext {σ I : Type} [Fintype σ] {d : ℕ} [Field K] [Infinite K]
    {A B : Matrix I (Mon σ d) K}
    (h : ∀ x, A *ᵥ evalVec d x = B *ᵥ evalVec d x) : A = B := by
  classical
  apply Matrix.toLin'.injective
  apply LinearMap.ext_on (span_evalVec d)
  rintro _ ⟨x, rfl⟩
  exact h x

lemma point_ext {I : Type} [Field K] [Infinite K] {A B : Matrix I e.MonIdx K}
    (h : ∀ z μ, A *ᵥ point z μ = B *ᵥ point z μ) : A = B := by
  apply evalVec_ext; intro x
  rw [← Sum.elim_comp_inl_inr x]
  exact h _ _

lemma read_point (M : Matrix e.Memory e.B R) (b : e.Memory → R) (z μ) :
    readMat M b *ᵥ point z μ = point z (μ + (M *ᵥ z + b)) := by
  rw [readMat, point, point, affMat_mulVec_evalVec]
  simp [fromBlocks_mulVec, ← Sum.elim_add_add, add_comm, add_left_comm]

lemma write_point (P : Matrix e.B e.B R) (z μ) :
    writeMat P *ᵥ point z μ = point (z + P *ᵥ (μ ∘ Sum.inr)) μ := by
  simp [writeMat, point, affMat_mulVec_evalVec, fromBlocks_mulVec, fromCols_mulVec]

lemma shift_point (b : e.B → R) (z μ) :
    shiftMat b *ᵥ point z μ = point (z + b) μ := by
  simp [shiftMat, point, affMat_mulVec_evalVec, ← Sum.elim_add_add]

lemma register_point (T : Matrix e.B e.B R) (z μ) :
    registerMat e T *ᵥ point z μ = point (T *ᵥ z) μ := by
  simp [registerMat, point, affMat_mulVec_evalVec, fromBlocks_mulVec]

lemma Machine.scanM_mulVec (m : e.Machine R) (b a) (z : e.B → R) :
    m.scanM b a *ᵥ z = (e.n * z m.r) • m.ctl.speed b a := by
  funext i
  simp [scanM, mulVec, dotProduct, ite_mul]
  ring

lemma Machine.scan_point (m : e.Machine R) (b a s z μ) :
    m.scanMat b a s *ᵥ point z μ =
      point z (μ + (e.n * z m.r + m.scanCarry b a s) • m.ctl.speed b a) := by
  rw [scanMat, read_point, scanM_mulVec, add_smul]

/-! ## Change of rings -/

section Map
variable [CommRing K] (φ : R →+* K)

def Control.map (ctl : e.Control R) : e.Control K where
  speed b a := φ ∘ ctl.speed b a
  pen := ctl.pen.map φ

def Machine.map (m : e.Machine R) : e.Machine K :=
  { m with η := fun i => φ ∘ m.η i
           move := fun v a => (m.move v a).map φ
           ctl := m.ctl.map φ }

lemma map_routed {S U V : Type} [DecidableEq S] (p) (A : S → Matrix V U R) :
    (routed p A).map φ = routed p (fun s => (A s).map φ) := by
  ext; simp [routed, apply_ite φ]

lemma map_copied {S I U V : Type} [DecidableEq S] (A : Matrix (I × V) (I × U) R) :
    (copied (S := S) A).map φ = copied (A.map φ) := by
  ext; simp [copied, apply_ite φ]

lemma map_shiftMat (b : e.B → R) :
    (shiftMat b).map φ = shiftMat (φ ∘ b) := by
  simp only [shiftMat, map_affMat, Matrix.map_one _ (map_zero φ) (map_one φ)]
  congr 1
  ext (i|i) <;> simp

lemma map_readMat (M : Matrix e.Memory e.B R) (b : e.Memory → R) :
    (readMat M b).map φ = readMat (M.map φ) (φ ∘ b) := by
  simp only [readMat, map_affMat, fromBlocks_map, Matrix.map_one _ (map_zero φ) (map_one φ),
    Matrix.map_zero _ (map_zero φ)]
  congr 1
  ext (i|i) <;> simp

lemma map_writeMat (P : Matrix e.B e.B R) :
    (writeMat P).map φ = writeMat (P.map φ) := by
  simp only [writeMat, map_affMat_linear, fromBlocks_map, fromCols_map,
    Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.map_zero _ (map_zero φ)]

namespace Machine
variable (m : e.Machine R)

lemma map_scanMat (b a s) :
    (m.scanMat b a s).map φ = (m.map φ).scanMat b a s := by
  rw [scanMat, scanMat, map_readMat]
  congr 1
  · ext; simp [scanM, Machine.map, Control.map, apply_ite φ]; rfl
  · ext
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, scanCarry, map_mul, map_sub,
      map_natCast, map_intCast]
    rfl

lemma map_op (a) : (m.op a).map φ = (m.map φ).op a := by
  cases a with
  | step => rw [op, op, map_copied]; rfl
  | scan => simp_rw [op, map_routed, map_scanMat]
  | write => simp_rw [op, map_routed, map_writeMat]; rfl
  | pulse b =>
    simp_rw [op, map_routed, map_shiftMat]
    congr 1; funext s; congr 1
    cases b <;> (ext; simp [Machine.map])

lemma map_run (li) : (m.run li).map φ = (m.map φ).run li := by
  induction li with
  | nil => exact Matrix.map_one _ (map_zero φ) (map_one φ)
  | cons a li ih => rw [run_cons, run_cons, Matrix.map_mul, map_op, ih]

lemma map_full : m.full.map φ = (m.map φ).full :=
  map_run φ m _

end Machine

variable (w : e.WorldData) (z : e.SampleData)

lemma map_family (σ : qbar →+* R) (t : Param w z → R) :
    (family w z σ t).map φ = family w z (φ.comp σ) (φ ∘ t) := by
  unfold family load Machine.map
  congr 1
  · funext i j; exact MvPolynomial.map_eval₂Hom ..
  · funext v a; ext i j; exact MvPolynomial.map_eval₂Hom ..

lemma eval_polyMachine (σ : qbar →+* K) (t : Param w z → K) :
    (polyMachine w z).map (MvPolynomial.eval₂Hom σ t) = family w z σ t := by
  rw [polyMachine, map_family]
  congr 1 <;> ext <;> simp

/-- Combine all parameters into one. -/
def pack (u : w.Param → K) (v : z.Param → K) (ctl : e.Control K) :
    Param w z → K
  | .move a => u a
  | .sample a => v a
  | .speed b a i => ctl.speed b a i
  | .pen i j => ctl.pen i j

lemma family_pack (σ : qbar →+* K) (u v ctl) :
    family w z σ (pack w z u v ctl) = load w z σ u v ctl := rfl

end Map

/-! ## Gauge group

Permutations of sectors with affine changes on the mobile register.
-/

/-- Sector routing with affine changes. -/
@[ext]
structure Gauge (e : Layout) (R : Type) [CommRing R] where
  perm : Equiv.Perm e.Sector
  aff : e.Sector → AGL e.B R

/-- Joint monomial matrix of a gauge block. -/
def reg : AGL e.B R →* Matrix e.MonIdx e.MonIdx R where
  toFun f := affMat e.deg (fromBlocks f.lin.val 0 0 1) (Sum.elim f.offset 0)
  map_one' := by simp
  map_mul' f g := by
    simp [affMat_mul, AGL.act, fromBlocks_multiply, fromBlocks_mulVec, ← Sum.elim_add_add]

lemma reg_point (f : AGL e.B R) (z μ) :
    reg f *ᵥ point z μ = point (f.act z) μ := by
  simp [reg, point, affMat_mulVec_evalVec, fromBlocks_mulVec, ← Sum.elim_add_add, AGL.act]

lemma reg_linear (g : GL e.B R) :
    reg (AGL.linear g) = registerMat e g.val := by
  simp [reg, registerMat]

lemma reg_shift (d : e.B → R) :
    reg (AGL.shift d) = shiftMat d := by
  simp [reg, shiftMat]

namespace Gauge

variable (g h : e.Gauge R)

instance : One (e.Gauge R) := ⟨⟨1, fun _ => 1⟩⟩

instance : Mul (e.Gauge R) :=
  ⟨fun g h => ⟨g.perm * h.perm, fun s => g.aff (h.perm s) * h.aff s⟩⟩

instance : Inv (e.Gauge R) :=
  ⟨fun g => ⟨g.perm⁻¹, fun s => (g.aff (g.perm⁻¹ s))⁻¹⟩⟩

@[simp] lemma perm_one : (1 : e.Gauge R).perm = 1 := rfl
@[simp] lemma aff_one (s) : (1 : e.Gauge R).aff s = 1 := rfl
@[simp] lemma perm_mul : (g * h).perm = g.perm * h.perm := rfl
@[simp] lemma aff_mul (s) : (g * h).aff s = g.aff (h.perm s) * h.aff s := rfl
@[simp] lemma perm_inv : g⁻¹.perm = g.perm⁻¹ := rfl
@[simp] lemma aff_inv (s) : g⁻¹.aff s = (g.aff (g.perm⁻¹ s))⁻¹ := rfl

instance : Group (e.Gauge R) where
  mul_assoc g h k := Gauge.ext (mul_assoc ..) (by funext s; simp [mul_assoc])
  one_mul g := Gauge.ext (by simp) (by funext s; simp)
  mul_one g := Gauge.ext (by simp) (by funext s; simp)
  inv_mul_cancel g := Gauge.ext (by simp) (by funext s; simp)

section Representation

variable {V : Type} [Fintype V] [DecidableEq V] (ρ : AGL e.B R →* Matrix V V R)

/-- Representation built from a representation of the affine block group. -/
def repr : e.Gauge R →* Matrix (e.Sector × V) (e.Sector × V) R where
  toFun g := routed g.perm (fun s => ρ (g.aff s))
  map_one' := by simp [routed_one]
  map_mul' g h := by simp [routed_mul_routed]

lemma repr_def : repr ρ g = routed g.perm (fun s => ρ (g.aff s)) := rfl

end Representation

/-- Matrix of the gauge in joint degrees. -/
def mat (g : e.Gauge R) : Matrix e.Full e.Full R := repr reg g

lemma mat_def : g.mat = routed g.perm (fun s => reg (g.aff s)) := rfl

@[simp] lemma mat_one : (1 : e.Gauge R).mat = 1 := _root_.map_one _

lemma mat_mul : (g * h).mat = g.mat * h.mat := _root_.map_mul _ _ _

@[simp] lemma mat_inv_mul : g⁻¹.mat * g.mat = 1 := by rw [← mat_mul]; simp
@[simp] lemma mat_mul_inv : g.mat * g⁻¹.mat = 1 := by rw [← mat_mul]; simp

end Gauge

abbrev FullMat (e : Layout) (R : Type) := Matrix e.Full e.Full R

section Twist

variable (g h : e.Gauge R) (A : e.FullMat R)

/-- Change gauge at the destination by `g`, source by `h`. -/
def twist : e.FullMat R := g.mat * A * h⁻¹.mat

lemma twist_twist (g' h') :
    twist g h (twist g' h' A) = twist (g * g') (h * h') A := by
  simp [twist, Gauge.mat_mul, mul_assoc]

@[simp] lemma twist_id : twist 1 1 A = A := by simp [twist]

@[simp] lemma twist_cancel : twist g⁻¹ h⁻¹ (twist g h A) = A := by simp [twist_twist]

@[simp] lemma twist_one : twist g g 1 = 1 := by simp [twist]

lemma twist_mul (B : e.FullMat R) (k) :
    twist g h (A * B) = twist g k A * twist k h B := by
  simp only [twist, ← mul_assoc]
  rw [mul_assoc _ k⁻¹.mat k.mat, Gauge.mat_inv_mul, mul_one]

lemma blk_twist (s t) :
    blk (twist g h A) (g.perm s) (h.perm t) =
      reg (g.aff s) * blk A s t * reg (h.aff t)⁻¹ := by
  simp [twist, Gauge.mat_def, blk_mul_routed, blk_routed_mul]

/-- Intertwining on one column-sector. -/
def MatchAt (B : e.FullMat R) (t : e.Sector) : Prop :=
  ∀ s, reg (g.aff s) * blk A s t =
    blk B (g.perm s) (h.perm t) * reg (h.aff t)

variable {g h A} {B : e.FullMat R} {t : e.Sector}

lemma MatchAt.twist_eq (hm : MatchAt g h A B t) (s) :
    blk (twist g h A) s (h.perm t) = blk B s (h.perm t) := by
  obtain ⟨s, rfl⟩ := g.perm.surjective s
  rw [blk_twist, hm, mul_assoc, ← _root_.map_mul]
  simp

lemma twist_eq_of_match (hm : ∀ t, MatchAt g h A B t) : twist g h A = B := by
  apply blk_ext; intro s t
  obtain ⟨t, rfl⟩ := h.perm.surjective t
  exact (hm t).twist_eq s

lemma match_routed {P Q : e.Sector → Matrix e.MonIdx e.MonIdx R}
    {p q : Equiv.Perm e.Sector}
    (hp : g.perm (p t) = q (h.perm t))
    (hm : reg (g.aff (p t)) * P t = Q (h.perm t) * reg (h.aff t)) :
    MatchAt g h (routed p P) (routed q Q) t := by
  intro s
  rw [blk_routed, blk_routed, ← hp]
  by_cases hst : s = p t
  · subst s; simpa using hm
  · simp [hst]

end Twist

/-- Vertex gauges. -/
abbrev Dress (e : Layout) (R : Type) [CommRing R] := Bool → e.Gauge R

/-- An instruction list interpreted in a change of gauges. -/
def worn (g : e.Dress R) (ops : e.Inst → e.FullMat R) (a : e.Inst) : e.FullMat R :=
  twist (g a.dst) (g a.src) (ops a)

lemma worn_worn (g h : e.Dress R) (ops) :
    worn g (worn h ops) = worn (g * h) ops :=
  funext fun _ => twist_twist ..

@[simp] lemma worn_id (ops : e.Inst → e.FullMat R) : worn 1 ops = ops :=
  funext fun _ => twist_id _

lemma Walk.twist_prod {v w} {li : List e.Inst} (h : Walk v w li)
    (g : e.Dress R) (ops) :
    twist (g w) (g v) (li.map ops).prod = (li.map (worn g ops)).prod := by
  induction h with
  | nil => exact twist_one _
  | cons a _ ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [twist_mul _ _ _ _ (g a.src), ih]
    rfl

lemma twist_full (g : e.Dress R) (m : e.Machine R) :
    twist (g false) (g false) m.full = (e.recipe.map (worn g m.op)).prod :=
  walk_recipe.twist_prod ..

/-! ## Remarks

Exact reindexing along a match of handles, optionally with a change of
de Rham gauge. Used also as the first step of approximate comparisons.
-/

abbrev MoveMat (e : Layout) (R : Type) := Matrix (e.J × e.MonIdx) (e.J × e.MonIdx) R

def moveGauge (D : GL e.B R) : e.MoveMat R :=
  (1 : Matrix e.J e.J R) ⊗ₖ registerMat e D.val

lemma moveGauge_def (D : GL e.B R) :
    moveGauge D = routed 1 (fun _ => reg (AGL.linear D)) := by
  rw [moveGauge, kron_as_routed, reg_linear]

lemma moveGauge_mul (D E : GL e.B R) :
    moveGauge (D * E) = moveGauge D * moveGauge E := by
  simp [moveGauge_def, routed_mul_routed]

@[simp] lemma moveGauge_one : moveGauge (1 : GL e.B R) = 1 := by
  simp [moveGauge_def, routed_one]

def pushMove (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R) (v : Bool)
    (A : e.MoveMat R) : e.MoveMat R :=
  reindexed p⁻¹ v (moveGauge (D (!v)) * A * moveGauge (D v)⁻¹)

omit [CommRing R] in
lemma reindexed_round (p : Bool → Equiv.Perm e.J) (v) (A : e.MoveMat R) :
    reindexed p v (reindexed p⁻¹ v A) = A := by
  ext; simp [reindexed]

lemma pushMove_comm (p D v) (A : e.MoveMat R) :
    moveGauge (D (!v)) * A = reindexed p v (pushMove p D v A) * moveGauge (D v) := by
  rw [pushMove, reindexed_round, mul_assoc, ← moveGauge_mul]
  simp

/-- Change of the pen under remarking. -/
def Control.push (ctl : e.Control R) (D : GL e.B R) : e.Control R :=
  { ctl with pen := D.val * ctl.pen }

@[simp] lemma Control.push_one (ctl : e.Control R) : ctl.push 1 = ctl := by
  simp [push]

structure Alignment (m m' : e.Machine R) (p : Bool → Equiv.Perm e.J)
    (D : Bool → GL e.B R) (g g' h : GL e.B e.Z) : Prop where
  base i : m'.handle false (p false i) * h = g * m.handle false i
  probe i : m'.handle true (p true i) * h = g' * m.handle true i
  finite_obs (x) : (g'.val *ᵥ x) m'.r = x m.r
  obs (x) : ((D true).val *ᵥ x) m'.r = x m.r
  label s : m'.tagLabel s = g.val *ᵥ m.tagLabel s
  eta s : m'.η s = (D false).val *ᵥ m.η s
  ctl : m'.ctl = m.ctl.push (D false)
  step v a : moveGauge (D (!v)) * m.move v a =
    reindexed p v (m'.move v a) * moveGauge (D v)

namespace Alignment

variable (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R)
  (g h : GL e.B e.Z)

def rename (i : e.Slot) : e.Slot :=
  { i with u := h.val *ᵥ i.u
           S := h.val * i.S * g⁻¹.val }

lemma rename_cancel (i) : rename g⁻¹ h⁻¹ (rename g h i) = i := by
  simp [rename, ← Matrix.mul_assoc]

def slotPerm : Equiv.Perm e.Slot where
  toFun := rename g h
  invFun := rename g⁻¹ h⁻¹
  left_inv := rename_cancel g h
  right_inv i := by simpa using rename_cancel g⁻¹ h⁻¹ i

def change (v : Bool) : Equiv.Perm e.Sector :=
  (slotPerm g h).prodCongr (p v)

def dress : e.Dress R :=
  fun v => ⟨change p g h v, fun _ => AGL.linear (D v)⟩

@[simp] lemma change_fst (v s) : (change p g h v s).1 = slotPerm g h s.1 := rfl
@[simp] lemma change_snd (v s) : (change p g h v s).2 = p v s.2 := rfl

@[simp] lemma perm_dress (v) : (dress p D g h v).perm = change p g h v := rfl
@[simp] lemma aff_dress (v s) : (dress p D g h v).aff s = AGL.linear (D v) := rfl

section
variable {p D g h} {g' : GL e.B e.Z} {m m' : e.Machine R}
    (a : Alignment m m' p D g g' h)
include a

lemma carry (b i s) : m'.scanCarry b i (change p g h true s) = m.scanCarry b i s := by
  have hs : m'.position true (change p g h true s) = g'.val *ᵥ m.position true s := by
    change (m'.handle true (p true s.2)).val *ᵥ (h.val *ᵥ _) = g'.val *ᵥ (_ *ᵥ _)
    rw [mulVec_mulVec, mulVec_mulVec]
    exact congrArg (fun x : GL e.B e.Z => x.val *ᵥ _) (a.probe s.2)
  rw [Machine.scanCarry, hs, a.finite_obs]
  rfl

lemma pulse (b s) :
    change p g h false (m.pulsePerm b s) = m'.pulsePerm b (change p g h false s) := by
  let f := (m.handle false s.2)⁻¹
  let q := (m'.handle false (p false s.2))⁻¹
  have h1 : h * f = q * g := by
    unfold f
    rw [mul_inv_eq_iff_eq_mul, mul_assoc]
    exact (inv_mul_eq_iff_eq_mul.mpr (a.base s.2).symm).symm
  have h1' : h.val * f.val = q.val * g.val := congrArg Units.val h1
  refine Prod.ext (Slot.ext rfl ?_ ?_ rfl) rfl
  · rw [Machine.pulsePerm_u]
    change h.val *ᵥ (s.1.u + signed b (f.val *ᵥ m.tagLabel s.1.tag)) =
      h.val *ᵥ s.1.u + signed b (q.val *ᵥ m'.tagLabel s.1.tag)
    rw [a.label, signed_mulVec, signed_mulVec, signed_mulVec,
      mulVec_add, mulVec_mulVec, h1', mulVec_mulVec]
  · rw [Machine.pulsePerm_S]
    change h.val * (s.1.S + signed b f.val) * g⁻¹.val =
      h.val * s.1.S * g⁻¹.val + signed b q.val
    cases b <;> simp [mul_add, add_mul, h1']

lemma step_match (v i t) :
    MatchAt (dress p D g h (!v)) (dress p D g h v)
      (m.op (.step v i)) (m'.op (.step v i)) t := by
  intro s
  have h' := congrArg (fun A => blk A s.2 t.2) (a.step v i)
  simp only [Machine.op, blk_copied, aff_dress, perm_dress, change_fst, change_snd,
    EmbeddingLike.apply_eq_iff_eq]
  split
  · rw [moveGauge_def, moveGauge_def] at h'
    rw [show s.2 = (1 : Equiv.Perm e.J) s.2 from rfl, blk_routed_mul, blk_mul_routed] at h'
    exact h'
  · simp

end

lemma exact_op [Field K] [Infinite K]
    {m m' : e.Machine K} {p} {D} {g g' h} (a : Alignment m m' p D g g' h) :
    worn (dress p D g h) m.op = m'.op := by
  funext opcode
  apply twist_eq_of_match; intro t
  cases opcode with
  | step => exact a.step_match _ _ t
  | scan =>
    rw [Machine.op, Machine.op]
    refine match_routed rfl ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, perm_dress, ← mulVec_mulVec, reg_point,
      Machine.scan_point, a.carry, a.ctl, AGL.act_linear, a.obs]
    rfl
  | pulse b =>
    rw [Machine.op, Machine.op]
    refine match_routed (a.pulse b t) ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, perm_dress, ← mulVec_mulVec,
      reg_point, shift_point, a.eta, signed_mulVec, AGL.act_linear, mulVec_add]
    rfl
  | write =>
    rw [Machine.op, Machine.op]
    refine match_routed rfl ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, ← mulVec_mulVec, reg_point,
      write_point, a.ctl, Control.push, AGL.act_linear, mulVec_add]

end Alignment

def remarked (w : e.WorldData) (z : e.SampleData) (σ : GQ) (g : GL e.B e.Z)
    (u : w.Param → ℂ) (v : z.Param → ℂ) (ctl : e.Control ℂ) : e.Machine ℂ :=
  { load w z (conjHom σ) u v ctl with
    tagLabel := fun s => g.val *ᵥ z.label s
    move := w.atPlace refHom u }

/-- Remarking after archimedean conjugation. -/
lemma remark_op {w : e.WorldData} {σ g} (hr : w.Remarks σ g)
    (z : e.SampleData) {u} (hu : UnitBound u) (v ctl) :
    ∃ (u' : w.Param → ℂ) (G : e.Dress ℂ), UnitBound u' ∧ (∀ b s, (G b).aff s = 1) ∧
      worn G (load w z (conjHom σ) u v ctl).op = (remarked w z σ g u' v ctl).op := by
  obtain ⟨p, ⟨g', h, hb, hp, ho⟩, hr⟩ := hr
  obtain ⟨u', hu', hr⟩ := hr u hu
  refine ⟨u', Alignment.dress p 1 g h, hu', by simp, Alignment.exact_op (g' := g') ?_⟩
  refine ⟨hb, hp, ho, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · simp [remarked, load]
  · simp [remarked, load]
  · simp [remarked, load]
  · simp [remarked, load, hr]

def Machine.cross (m : e.Machine R) (w' : e.WorldData)
    (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R) (g : GL e.B e.Z) : e.Machine R where
  tagLabel s := g.val *ᵥ m.tagLabel s
  handle := w'.handle
  r := w'.r
  η s := (D false).val *ᵥ m.η s
  move v i := pushMove p D v (m.move v i)
  ctl := m.ctl.push (D false)

/-- Exact gauge change to cross worlds. -/
lemma cross_op [Field K] [Infinite K] {w w' : e.WorldData} {p g}
    (hm : HandleMatch w w' g p) {D : Bool → GL e.B K}
    (ho : ∀ x, ((D true).val *ᵥ x) w'.r = x w.r)
    (z : e.SampleData) (σ u v ctl) :
    let m := load w z σ u v ctl
    ∃ G : e.Dress K, (∀ b s, (G b).aff s = AGL.linear (D b)) ∧
      worn G m.op = (m.cross w' p D g).op := by
  obtain ⟨g', h, hb, hp, hr⟩ := hm
  exact ⟨Alignment.dress p D g h, fun _ _ => rfl,
    Alignment.exact_op (g' := g') ⟨hb, hp, hr, ho, fun _ => rfl, fun _ => rfl, rfl,
      fun _ _ => pushMove_comm ..⟩⟩

end OAI.NumberTheory.Transcendence.Mobile.Layout
