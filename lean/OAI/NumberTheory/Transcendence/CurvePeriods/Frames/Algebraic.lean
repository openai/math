module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Spec
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Results
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Greedy
import OAI.NumberTheory.Transcendence.Exponential.CM.Basis

/-!
# Relaxing the rational-basis condition to a ground-number-field condition

Betti convergence combined with geometry yields convergence for a
larger class of systems. Basis changes can be taken over the coefficient
field instead of over ℚ (with a compatibility requirement at finite
places built into `IsRepeated` here).

Proof by restriction of scalars. The rational enlarged system has each
desired system as a filtered retract. As in One/Companions/Blocks
(on subfields of ℂ) we use the trace-dual splitting to see this.

We also show (`exists_encodings`) how arbitrary test matrices with
entries in comparison fields propagate from *polynomials* with ground
field coefficients in a single comparison system.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Frames

open Matrix Module Arith
open scoped Kronecker

/-- A local Betti framing. Here coefficients are in the ground field. -/
structure Framing (K n : Type) [Field K] [Fintype n] [DecidableEq n] where
  r : Matrix n n K
  unit : IsUnit r
  wt : n → ℝ

namespace Framing

variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]
  (F : Framing K n)

section
variable {L : Type} [Field L] [Algebra K L]
  (T : Matrix n n L)

/-- Chart; T is the transposed local comparison. -/
def matrix : Matrix n n L := F.r.map (algebraMap K L) * T

@[implicit_reducible]
def tests : Tests K L (n → K) :=
  .ofMatrix K (F.matrix T) F.wt

lemma tests_apply (j : n) (x : n → K) :
    (F.tests T).row j x = (F.matrix T *ᵥ fun j => algebraMap K L (x j)) j :=
  Tests.ofMatrix_apply ..

lemma matrix_unit (h : IsUnit T) : IsUnit (F.matrix T) :=
  (F.unit.map (algebraMap K L).mapMatrix).mul h

lemma spans (h : IsUnit T) : (F.tests T).Spans :=
  Tests.ofMatrix_spans K (linearIndependent_rows_of_isUnit (F.matrix_unit T h)) _

lemma unit_from_ext {R : Matrix n n K} (h : IsUnit (R.map (algebraMap K L))) :
    IsUnit R := by
  simpa only [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, isUnit_map_iff] using h

/-- A greedy criterion to realize weighted rows by a Betti framing.
Here we produce *selected* rows and the guarantee that also all the
non-selected rows inhabit the appropriate flags. -/
lemma greedy {J : Type} [Finite J]
    (R : Matrix J n K) (w : J → ℝ) :
    let A := Tests.ofMatrix K (R.map (algebraMap K L) * T) w
    A.Spans →
    ∃ G : Framing K n,
      (∀ k : n, ∃ j, G.wt k = w j ∧ (G.tests T).row k = A.row j) ∧
      ∀ j : J, A.row j ∈ (G.tests T).flag (w j) := by
  intro A h
  obtain ⟨r,hr⟩ := h.exists_optimal' (finrank_fintype_fun_eq_card K).symm
  let R' : Matrix n n K := R.submatrix r id
  have u : IsUnit (R'.map (algebraMap K L) * T) := by
    exact linearIndependent_rows_iff_isUnit.mp ((Tests.ofMatrix_li_iff K _ (w ∘ r)).mp hr.1.2)
  let G : Framing K n := ⟨R', unit_from_ext (isUnit_of_mul_isUnit_left u), w ∘ r⟩
  exact ⟨G, fun k => ⟨r k,rfl,rfl⟩, hr.pulls⟩

end

variable {m : Type} [Fintype m] [DecidableEq m]

variable (m) in
def copies : Framing K (n × m) where
  r := F.r ⊗ₖ (1 : Matrix m m K)
  unit := Matrix.IsUnit.kronecker F.unit isUnit_one
  wt j := F.wt j.1

def IsRepeated (G : Framing K (n × m)) : Prop :=
  ∃ H : Framing K n, G = H.copies m

variable [NumberField K] {S : Marks K} (i : RootI K)

@[implicit_reducible]
def system (c : Comparison K n) (f : S → Framing K n) :
    TestSystem S n where
  test v := (f v).tests (c.here i v.val)ᵀ
  spans v := (f v).spans _ ((isUnit_transpose _).mpr (c.unit_here i v.val))

@[implicit_reducible]
def stages (c : Comparison K m) (f : S → Framing K (n × m)) :
    TestSystem S (n × m) :=
  system i (Comparison.prod 1 c) f

lemma stages_test (c : Comparison K m) (f : S → Framing K (n × m)) (v : S) :
    (stages i c f).test v =
      (f v).tests ((1 : Matrix n n _) ⊗ₖ (c.here i v.val)ᵀ) := by
  change (f v).tests ((Comparison.prod 1 c).here i v.val)ᵀ = _
  rw [Comparison.here_prod, Comparison.here_one, ← kroneckerMap_transpose, transpose_one]

end Framing
end OAI.NumberTheory.Transcendence.CurvePeriods.Frames
end
end

/-! ## Restriction of scalars to ℚ -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Framing
open Matrix Module Arith
open scoped Kronecker

variable {K n m : Type} [Field K] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
lemma pulls_matrix {L : Type} [Field L] [Algebra K L]
    (A : Matrix n n L) (B : Matrix m m L) (a : n → ℝ) (b : m → ℝ)
    (R : Matrix m n K)
    (h : B * R.map (algebraMap K L) = R.map (algebraMap K L) * A)
    (w : ∀ i j, b i ≠ a j → R i j = 0) :
    (Tests.ofMatrix K A a).Pulls (Tests.ofMatrix K B b) R.toLin' := by
  intro i
  let f := algebraMap K L
  have eq : ((Tests.ofMatrix K B b).row i).comp R.toLin' =
      ∑ j, f (R i j) • (Tests.ofMatrix K A a).row j := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, toLin'_apply, Tests.ofMatrix_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [funext (f.map_mulVec R x), mulVec_mulVec, h, ← mulVec_mulVec]
    rfl
  rw [eq]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  by_cases hij : b i = a j
  · exact Submodule.smul_mem _ _ (Tests.row_mem_flag_of_le hij.le)
  · rw [w i j hij, map_zero, zero_smul]
    exact Submodule.zero_mem _

variable [NumberField K] {l : Type} [Fintype l] [DecidableEq l]
  (b : Basis l ℚ K)

/-- Restrict scalars. We write in trace-dual basis, in which
multiplication by a scalar is `Exponential.dualAction`. -/
def res : Matrix n n K →+* Matrix (n × l) (n × l) ℚ :=
  (compRingEquiv n l ℚ).toRingHom.comp (Exponential.dualAction b).mapMatrix

lemma res_apply (A : Matrix n n K) (i j : n × l) :
    res b A i j = Exponential.dualAction b (A i.1 j.1) i.2 j.2 := rfl

lemma res_transpose (A : Matrix n n K) :
    (res b A)ᵀ = res b.traceDual Aᵀ := by
  ext
  rw [transpose_apply, res_apply, res_apply, transpose_apply,
    Exponential.dualAction_eq_leftMul_traceDual b]
  rfl

variable (n) in
def lift : Matrix (n × l) n K :=
  of fun i j => if i.1 = j then b i.2 else 0

variable (n) in
def proj : Matrix n (n × l) K :=
  (lift n b.traceDual)ᵀ

lemma res_lift (A : Matrix n n K) :
    (res b A).map (algebraMap ℚ K) * lift n b = lift n b * A := by
  ext ⟨i,k⟩ j
  simp only [mul_apply, lift, of_apply, Fintype.sum_prod_type, map_apply, res_apply,
    mul_ite, ite_mul, mul_zero, zero_mul, ← Finset.ite_sum_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Exponential.dualAction_apply, ← Algebra.smul_def, b.sum_repr]
  rw [mul_comm]

lemma proj_res (A : Matrix n n K) :
    A * proj n b = proj n b * (res b A).map (algebraMap ℚ K) := by
  apply transpose_injective
  rw [transpose_mul, transpose_mul, proj, transpose_transpose,
    ← transpose_map, res_transpose, res_lift]

lemma proj_lift : proj n b * lift n b = 1 := by
  have h : ∑ k, b.traceDual k * b k = 1 := by
    let x : K →+* ℂ := Classical.ofNonempty
    apply x.injective
    simpa only [map_sum, map_mul, map_one, dotProduct, Function.comp_apply, ite_true]
      using Exponential.dotProduct_embeddings_traceDual b x x
  ext i j
  simp only [proj, lift, mul_apply, transpose_apply, of_apply, Fintype.sum_prod_type,
    ite_mul, zero_mul, mul_ite, mul_zero, ← Finset.ite_sum_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, h, one_apply]
  simp only [eq_comm]

section Local

variable {L : Type} [Field L] [CharZero L] [Algebra K L]
  (F : Framing K n) (T : Matrix n n L)

omit [CharZero L] in
lemma kron_lift :
    (T ⊗ₖ (1 : Matrix l l L)) * (lift n b).map (algebraMap K L) =
      (lift n b).map (algebraMap K L) * T := by
  ext ⟨i,k⟩ j
  simp only [lift, mul_apply, of_apply, map_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, one_apply, apply_ite (algebraMap K L), map_zero,
    mul_ite, ite_mul, mul_zero, zero_mul, mul_one,
    ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_comm]

omit [CharZero L] in
lemma proj_kron :
    T * (proj n b).map (algebraMap K L) =
      (proj n b).map (algebraMap K L) * (T ⊗ₖ (1 : Matrix l l L)) := by
  apply transpose_injective
  rw [transpose_mul, transpose_mul, ← transpose_map, proj, transpose_transpose,
    ← kroneckerMap_transpose, transpose_one, kron_lift]

def enlarged : Matrix (n × l) (n × l) L :=
  (res b F.r).map (algebraMap ℚ L) * (T ⊗ₖ (1 : Matrix l l L))

lemma enlarged_pulls :
    let A := F.tests T
    let B := Tests.ofMatrix K (enlarged b F T) (fun x => F.wt x.1)
    A.Pulls B (lift n b).toLin' ∧ B.Pulls A (proj n b).toLin' := by
  have e : (res b F.r).map (algebraMap ℚ L) =
      ((res b F.r).map (algebraMap ℚ K)).map (algebraMap K L) := by
    ext
    exact (map_ratCast (algebraMap K L) _).symm
  constructor
  · apply pulls_matrix
    · rw [matrix, enlarged, Matrix.mul_assoc, kron_lift, ← Matrix.mul_assoc, e,
        ← Matrix.map_mul, res_lift, Matrix.map_mul, Matrix.mul_assoc]
    · intro i j h
      exact ite_eq_right (ne_of_apply_ne F.wt h)
  · apply pulls_matrix
    · rw [matrix, enlarged, Matrix.mul_assoc, proj_kron, ← Matrix.mul_assoc, e,
        ← Matrix.map_mul, proj_res, Matrix.map_mul, Matrix.mul_assoc]
    · intro i j h
      exact ite_eq_right (ne_of_apply_ne F.wt h.symm)

end Local

section Commute

variable (T : Matrix m m ℂ)

local notation "C" => ((1 : Matrix n n ℂ) ⊗ₖ T ⊗ₖ (1 : Matrix l l ℂ))

lemma res_commute (F : Framing K n) :
    Commute ((res b (F.copies m).r).map (algebraMap ℚ ℂ)) C := by
  let R := (res b (F.copies m).r).map (algebraMap ℚ ℂ)
  let R' := (res b F.r).map (algebraMap ℚ ℂ)
  have eq (i j : n) (x y : m) (a c : l) :
      R ((i,x),a) ((j,y),c) = if x = y then R' (i,a) (j,c) else 0 := by
    by_cases h : x = y <;>
      simp only [R, R', map_apply, res_apply, copies, kroneckerMap_apply, one_apply, h] <;>
      simp
  change R * C = C * R
  ext ⟨⟨i,x⟩,a⟩ ⟨⟨j,y⟩,c⟩
  simp only [mul_apply, Fintype.sum_prod_type, eq, kroneckerMap_apply,
    one_apply, mul_ite, ite_mul, zero_mul, mul_zero, one_mul, mul_one,
    ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_comm]

lemma enlarged_compat (F : Framing K (n × m)) (h : F.IsRepeated) :
    let R := (res b F.r).map (algebraMap ℚ ℂ)
    RespectsWeight (fun i => F.wt i.1) (R * C * R⁻¹) := by
  obtain ⟨G,rfl⟩ := h
  intro R
  have h : IsUnit R :=
    ((G.copies m).unit.map (res b)).map (algebraMap ℚ ℂ).mapMatrix
  rw [(show Commute R C from res_commute b T G).eq, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv R (isUnit_iff_isUnit_det R |>.mp h), Matrix.mul_one]
  intro i j ne
  rw [kroneckerMap_apply, kroneckerMap_apply, one_apply_ne (ne_of_apply_ne G.wt ne),
    zero_mul, zero_mul]

end Commute

variable {S : Marks K} (i : RootI K)

include b in
lemma cvg_with [GeometryResults] {A : CmpFamily K} (hA : A.Converges i S)
    (c : Comparison K m) (hc : A.mem c)
    (f : S → Framing K (n × m)) (hf : ∀ p : S.finite, (f (S.fin p)).IsRepeated) :
    (stages i c f).Converges := by
  let c₁ := (1 : Comparison K n).prod c
  let c₂ := c₁.prod (1 : Comparison K l)
  let B : Betti S c₂ :=
    { r := fun v => res b (f v).r
      unit := fun v => (f v).unit.map (res b)
      wt := fun v j => (f v).wt j.1
      compat := by
        intro p v
        simp only [c₂, c₁, Comparison.mat_prod, Comparison.mat_one,
          ← kroneckerMap_transpose, transpose_one]
        exact enlarged_compat b _ _ (hf p) }
  have cv := hA _ c₂ (A.prod (A.prod A.one hc) A.one) B
  let T (v : S) := (c₁.here i v.val)ᵀ
  have test (v : S) : (B.system i).toTest.test v =
      Tests.ofMatrix K (enlarged b (f v) (T v)) (fun j => (f v).wt j.1) := by
    change Tests.ofMatrix K (B.test i v) (B.wt v) = _
    rw [Betti.test_eq]
    unfold c₂
    rw [Comparison.here_prod, Comparison.here_one, ← kroneckerMap_transpose, transpose_one]
    rfl
  refine GeometryResults.retract cv (lift _ b).toLin' (proj _ b).toLin' ?_ ?_ ?_
  · rw [← Matrix.toLin'_mul, proj_lift, Matrix.toLin'_one]
  · intro v; rw [test]; exact (enlarged_pulls b (f v) (T v)).1
  · intro v; rw [test]; exact (enlarged_pulls b (f v) (T v)).2

/-- Betti convergence for the family implies convergence also for
these algebraic frames. -/
public theorem stages_converge [GeometryResults] {A : CmpFamily K} (hA : A.Converges i S)
    (c : Comparison K m) (hc : A.mem c)
    (f : S → Framing K (n × m)) (hf : ∀ p : S.finite, (f (S.fin p)).IsRepeated) :
    (stages i c f).Converges :=
  cvg_with (finBasis ℚ K) i hA c hc f hf

end OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Framing

/-! ## Encoding arbitrary tests by polynomials over K -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Frames

open Matrix Module Arith MvPolynomial

variable {K d σ : Type} [Field K]
  [Fintype d] [DecidableEq d]
  [Fintype σ] [DecidableEq σ]

section
variable {L : Type} [Field L] [Algebra K L]

/-- Polynomial encoding, with evaluation recovering a system of local
tests up to one scalar. T is a transposed comparison. -/
structure Encoding (x : σ → K) (T : Matrix σ σ L)
    (B : Matrix d d L) (w : d → ℝ) where
  unit : IsUnit T
  unitB : IsUnit B
  m : ℝ
  low (i) : m ≤ w i
  P : d → d → MvPolynomial σ K
  δ : ℕ
  deg (i j) : (P i j).totalDegree ≤ δ
  s : L
  ne : s ≠ 0
  eval (i j) : aeval (T *ᵥ (algebraMap K L ∘ x)) (P i j) = s * B i j

/-- Special case for finite places. -/
def Encoding.Plain {x : σ → K} {T : Matrix σ σ L} {B : Matrix d d L} {w}
    (e : Encoding x T B w) : Prop :=
  T = 1 ∧ e.δ = 0 ∧
    ∃ R : Matrix d d K, R.map (algebraMap K L) = B ∧ ∀ i j, e.P i j = C (R i j)

open IntermediateField

omit [Fintype σ] [DecidableEq σ] in
open scoped algebraAdjoinAdjoin in
lemma clear_encoding {ι : Type} [Finite ι] (z : σ → L) (v : ι → L)
    (h : ∀ i, v i ∈ adjoin K (Set.range z)) :
    ∃ s : L, s ≠ 0 ∧ ∀ i, ∃ p : MvPolynomial σ K, aeval z p = s * v i := by
  let R := Algebra.adjoin K (Set.range z)
  let E := adjoin K (Set.range z)
  obtain ⟨⟨b, hb⟩, vb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) (fun i => (⟨v i, h i⟩ : E))
  refine ⟨b.val, fun h0 => nonZeroDivisors.ne_zero hb (Subtype.ext h0), ?_⟩
  intro i
  obtain ⟨g,hg⟩ := vb i
  have mem : b.val * v i ∈ Algebra.adjoin K (Set.range z) := by
    have eq : g.val = b.val * v i := congrArg Subtype.val hg
    rw [← eq]
    exact g.property
  rwa [Algebra.adjoin_range_eq_range_aeval] at mem

variable {T : Matrix σ σ L} {B : Matrix d d L}

lemma encode (x : σ → K) (t : IsUnit T) (b : IsUnit B) (w : d → ℝ)
    (h : ∀ i j, B i j ∈ adjoin K (Set.range (T *ᵥ (algebraMap K L ∘ x)))) :
    Nonempty (Encoding x T B w) := by
  obtain ⟨m, hm⟩ := Finite.exists_ge w
  obtain ⟨s, ns, h⟩ := clear_encoding _ (fun z : d × d => B z.1 z.2) (fun _ => h _ _)
  choose P eq using h
  obtain ⟨δ, deg⟩ := Finite.exists_le (fun k => (P k).totalDegree)
  exact ⟨t, b, m, hm, fun i j => P (i, j), δ, fun i j => deg (i,j), s, ns, fun i j => eq (i,j)⟩

lemma encode_plain (x : σ → K) (t : T = 1) (b : IsUnit B) (w : d → ℝ)
    (h : ∀ i j, B i j ∈ (⊥ : IntermediateField K L)) :
    ∃ e : Encoding x T B w, e.Plain := by
  obtain ⟨m, hm⟩ := Finite.exists_ge w
  choose r hr using fun i j => mem_bot.mp (h i j)
  subst T
  exact ⟨⟨isUnit_one, b, m, hm, fun i j => C (r i j), 0, by simp,
    1, one_ne_zero, by simp [hr]⟩, rfl, rfl, of r, Matrix.ext hr, fun _ _ => rfl⟩

end

variable [NumberField K]

/-- A pointed comparison: rational center on the de Rham side, hence
hybrid values `z` on the Betti side. Ordered for convenience by inclusion
of all the hybrid-value fields. -/
structure Center (_i : RootI K) (A : CmpFamily K) where
  shape : Type
  [ft : Fintype shape]
  [dec : DecidableEq shape]
  c : Comparison K shape
  mem : A.mem c
  x : shape → K

attribute [instance] Center.ft Center.dec

variable {A : CmpFamily K} {i : RootI K}

namespace Center

instance : Nonempty (Center i A) :=
  ⟨Unit, 1, A.one, 0⟩

open IntermediateField Filter

variable (p q : Center i A)

def z (v : Place K) : p.shape → v.Completion :=
  (p.c.here i v)ᵀ *ᵥ (algebraMap K _ ∘ p.x)

def fld (v : Place K) : IntermediateField K v.Completion :=
  adjoin K (Set.range (p.z v))

instance : Preorder (Center i A) :=
  Preorder.lift fld

def add : Center i A :=
  ⟨p.shape ⊕ q.shape, p.c.sum q.c, A.sum p.mem q.mem, Sum.elim p.x q.x⟩

lemma z_add (v : Place K) :
    (p.add q).z v = Sum.elim (p.z v) (q.z v) := by
  change ((p.c.sum q.c).here i v)ᵀ *ᵥ (algebraMap K _ ∘ Sum.elim p.x q.x) =
    (Sum.elim (p.z v) (q.z v) : p.shape ⊕ q.shape → _)
  simp only [Comparison.here_sum, fromBlocks_transpose, transpose_zero,
    fromBlocks_mulVec, zero_mulVec, add_zero, zero_add]
  rfl

instance : IsDirectedOrder (Center i A) := by
  constructor
  intro p q
  refine ⟨p.add q, fun v => adjoin.mono _ _ _ ?_, fun v => adjoin.mono _ _ _ ?_⟩
  · rintro _ ⟨j, rfl⟩
    rw [z_add]
    exact ⟨Sum.inl j, rfl⟩
  · rintro _ ⟨j, rfl⟩
    rw [z_add]
    exact ⟨Sum.inr j, rfl⟩

lemma eventually_mem {v : Place K} {a} (ha : a ∈ A.field i v) :
    ∀ᶠ p : Center i A in atTop, a ∈ p.fld v := by
  classical
  induction ha using IntermediateField.adjoin_induction with
  | algebraMap => exact Eventually.of_forall (fun _ => _root_.algebraMap_mem _ _)
  | add _ _ _ _ h k => exact h.mp (k.mono fun _ hk hh => add_mem hh hk)
  | mul _ _ _ _ h k => exact h.mp (k.mono fun _ hk hh => mul_mem hh hk)
  | inv _ _ h => exact h.mono fun _ hh => inv_mem hh
  | mem _ h =>
    obtain ⟨n, _, c, hc, j, k, rfl⟩ := h
    let r : Center i A := ⟨n, c, hc, Pi.single j 1⟩
    filter_upwards [eventually_ge_atTop r] with p hp
    refine hp v (subset_adjoin _ _ ⟨k, ?_⟩)
    change ((c.here i v)ᵀ *ᵥ (algebraMap K _ ∘ Pi.single j 1)) k = _
    rw [show algebraMap K v.Completion ∘ Pi.single j 1 = Pi.single j 1 by
      funext t; simp [Pi.single_apply, apply_ite (algebraMap _ _)], mulVec_single_one]
    rfl

end Center

open Filter

/-- Simultaneous encoding by one comparison in the family, at one center. -/
theorem exists_encodings {S : Marks K} (B : BasisSystem S d)
    (h : B.toTest.DefinedOver (A.coeff i S)) :
    ∃ (p : Center i A) (e : ∀ v : S,
      Encoding p.x (p.c.here i v.val)ᵀ (B.matrix v) (B.wt v)),
      ∀ t, (e (S.fin t)).Plain := by
  have entry (v : S) : ∀ j k, B.matrix v j k ∈ A.field i v.val :=
    (Tests.ofMatrix_definedOver _ (B.wt v)).mp (h v)
  have ev : ∀ᶠ p : Center i A in atTop, ∀ (v : S) j k,
      B.matrix v j k ∈ p.fld v.val := by
    simp only [eventually_all]
    exact fun v j k => Center.eventually_mem (entry v j k)
  obtain ⟨p, hp⟩ := ev.exists
  have enc (v : S) : ∃ e : Encoding p.x (p.c.here i v.val)ᵀ (B.matrix v) (B.wt v),
      ¬v.val.IsInf → e.Plain := by
    induction v using S.elim with
    | arch v =>
      obtain ⟨e⟩ := encode p.x ((isUnit_transpose _).mpr (p.c.unit_here i _))
        (B.unit (S.inf v)) (B.wt (S.inf v)) (hp (S.inf v))
      exact ⟨e, fun hv => (hv (Place.isInf_inf v)).elim⟩
    | nonarch t =>
      have ef : A.field i (S.fin t).val = ⊥ := A.field_fin i _
      have ent := entry (S.fin t)
      rw [ef] at ent
      have one : (p.c.here i (S.fin t).val)ᵀ = 1 := by
        rw [Marks.fin_val, Comparison.here_fin, transpose_one]
      obtain ⟨e, he⟩ := encode_plain p.x one (B.unit _) (B.wt (S.fin t)) ent
      exact ⟨e, fun _ => he⟩
  choose e he using enc
  exact ⟨p, e, fun t => he (S.fin t) (Place.not_isInf_fin t.val)⟩

end OAI.NumberTheory.Transcendence.CurvePeriods.Frames
