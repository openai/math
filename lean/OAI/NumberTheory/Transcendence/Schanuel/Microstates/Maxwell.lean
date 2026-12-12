module

public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.LinearAction
public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Interpolation

@[expose] public noncomputable section
open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Microstates

open OAI.Analysis.MatrixNorm

open Matrix CAT
open scoped Kronecker unitInterval

variable (d : Microstates) [StateSpace.Facts] [Ready] [GLAction]

variable {ι κ α β : Type}

section Actions
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Finite α] [Finite β]

/-- Square with reindexing; easy to test by entries. -/
lemma gl_reindex_of_entries {M : Matrix ι κ ℂ} {N} (h : InversePair M N)
    (e : ι ≃ α) (f : κ ≃ β) (A : Matrix α β ℂ)
    (hA : ∀ i j, A (e i) (f j) = M i j) (x : d.Pad κ) :
    d.gl A (d.reindex f x) = d.reindex e (d.gl M x) := by
  have ha : A = Matrix.reindex e f M := by
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := f.surjective j
    simp [hA]
  rw [ha, d.gl_reindex h, d.reindex_symm]

end Actions

/-- Independent action on each item of a tensorFamily. -/
lemma gl_tensorFamily [s : Fintype α] [dac : DecidableEq α] {ι κ : α → Type}
    [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (κ i)]
    {A : ∀ i, Matrix (ι i) (κ i) ℂ} {B : ∀ i, Matrix (κ i) (ι i) ℂ}
    (h : ∀ i, InversePair (A i) (B i)) (x : ∀ i, d.Pad (κ i)) :
    d.gl (Matrix.blockDiagonal' A) (d.tensorFamily x) = d.tensorFamily fun i => d.gl (A i) (x i) := by
  revert α
  apply @Circuit.nary_induction
  · intros
    exact Subsingleton.elim _ _
  · intro α s dac' i ih dac ι κ _ _ _ _ A B h x
    obtain rfl : dac' = dac := Subsingleton.elim ..
    have rest := InversePair.blockDiagonal' (fun j : {j // j ≠ i} => h j)
    rw [d.tensorFamily_splitAt x i, d.tensorFamily_splitAt (fun i => d.gl (A i) (x i)) i,
      d.gl_reindex_of_entries ((h i).fromBlocks rest) (unpeel i _)]
    · rw [d.gl_tensor (h i) rest, ih]
      exact fun _ => h _
    · rintro (p | ⟨j, p⟩) (q | ⟨k, q⟩)
      · exact Matrix.blockDiagonal'_apply_eq ..
      · exact Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm k.property)
      · exact Matrix.blockDiagonal'_apply_ne _ _ _ j.property
      · change (blockDiagonal' A) ⟨j.val, p⟩ ⟨k.val, q⟩ =
          (blockDiagonal' (fun j : {j // j ≠ i} => A j)) ⟨j, p⟩ ⟨k, q⟩
        by_cases hj : j = k
        · subst hj; rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq]
        · rw [blockDiagonal'_apply_ne _ _ _ (Subtype.coe_injective.ne hj),
            blockDiagonal'_apply_ne _ _ _ hj]

lemma gl_tensorRows [Fintype α] [DecidableEq α]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : α → Matrix ι κ ℂ} {B : α → Matrix κ ι ℂ}
    (h : ∀ i, InversePair (A i) (B i)) (x : α → d.Pad κ) :
    d.gl (rowBlockDiagonal A) (d.tensorRows x) = d.tensorRows fun i => d.gl (A i) (x i) := by
  rw [tensorRows, tensorRows, d.gl_reindex_of_entries (InversePair.blockDiagonal' h)
    (Equiv.sigmaEquivProd α ι)]
  · rw [d.gl_tensorFamily h]
  · rintro ⟨i, p⟩ ⟨j, q⟩
    change rowBlockDiagonal A (i, p) (j, q) = _
    by_cases e : i = j
    · subst j; rw [blockDiagonal'_apply_eq, rowBlockDiagonal_same]
    · rw [blockDiagonal'_apply_ne _ _ _ e, rowBlockDiagonal_apply, ite_eq_right e]

lemma gl_one_kron_tensorRows [Fintype α] [DecidableEq α]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι κ ℂ} {B} (h : InversePair A B) (x : α → d.Pad κ) :
    d.gl (1 ⊗ₖ A) (d.tensorRows x) = d.tensorRows fun i => d.gl A (x i) := by
  rw [← rowBlockDiagonal_const]
  exact d.gl_tensorRows (fun _ => h) x

omit [Ready] [GLAction] in
lemma single_prod [Finite α] (x : α → d.Pad Unit) :
    d.tensorScalars x = d.reindex (Equiv.prodPUnit ..) (d.tensorRows x) := d.reindex_trans ..

/-- Independent scalars on singletons. -/
lemma gl_tensorScalars [Fintype α] [DecidableEq α] {f : α → ℂ}
    (hf : ∀ i, f i ≠ 0) (x : α → d.Pad Unit) :
    d.gl (diagonal f) (d.tensorScalars x) =
      d.tensorScalars fun i => d.gl (f i • 1) (x i) := by
  have h (i : α) : InversePair (f i • (1 : Matrix Unit Unit ℂ)) ((f i)⁻¹ • 1) :=
    InversePair.one.smul (mul_inv_cancel₀ (hf i))
  rw [single_prod, single_prod, d.gl_reindex_of_entries (InversePair.rowBlockDiagonal h) (Equiv.prodPUnit ..)]
  · rw [d.gl_tensorRows h]
  · rintro ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    change diagonal f i j = _
    simp [diagonal_apply, rowBlockDiagonal_apply]

variable {d}

/-- Exact Maxwell symmetry: unitary remixing any number of copies fixes the copy tensor power. -/
structure Maxwell [Finite ι] (x : d.Pad ι) : Prop where
  fixed [DecidableEq ι] {α : Type} [Fintype α] [DecidableEq α]
      {U : Matrix α α ℂ} (h : InversePair U Uᴴ) :
      d.gl (U ⊗ₖ 1) (d.tensorRows fun _ => x) = d.tensorRows fun _ => x

omit [GLAction] in
lemma maxwell_of_fixed [Finite ι] [di : DecidableEq ι] (x : d.Pad ι)
    (hx : ∀ {α : Type} [Fintype α] [DecidableEq α] (U : Matrix α α ℂ),
      InversePair U Uᴴ → d.gl (U ⊗ₖ 1) (d.tensorRows fun _ => x) = d.tensorRows fun _ => x) :
    Maxwell x := by
  constructor
  intro de
  have : de = di := Subsingleton.elim ..
  subst de
  intro α _ _ U h
  exact hx U h

omit [GLAction] in
lemma Maxwell.of_empty [Finite ι] [IsEmpty ι] (x : d.Pad ι) : Maxwell x := by
  constructor
  intros _ _ _ _ _ _
  exact Subsingleton.elim _ _

lemma Maxwell.gl [Fintype ι] [Fintype κ] [dκ : DecidableEq κ] [DecidableEq ι]
    {x : d.Pad κ} (hx : Maxwell x) {M : Matrix ι κ ℂ} {N} (h : InversePair M N) :
    Maxwell (d.gl M x) := by
  apply maxwell_of_fixed
  intro α _ _ U hU
  rw [← d.gl_one_kron_tensorRows h (fun _ => x)]
  have sq :
      (U ⊗ₖ (1 : Matrix ι ι ℂ)) * (1 ⊗ₖ M) = (1 ⊗ₖ M) * (U ⊗ₖ (1 : Matrix κ κ ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  have h' := InversePair.kronecker (InversePair.one (ι := α)) h
  rw [← d.gl_mul (hU.kronecker InversePair.one) h', sq,
    d.gl_mul h' (hU.kronecker InversePair.one), hx.fixed hU]

lemma Maxwell.reindex [Finite ι] [Finite κ] {x : d.Pad ι} (hx : Maxwell x) (e : ι ≃ κ) :
    Maxwell (d.reindex e x) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [← d.gl_pmat]
  exact hx.gl (InversePair.pmat e)

private lemma fixed_sum_iff [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype α] [DecidableEq α] (x : d.Pad (α × (ι ⊕ κ))) {U : Matrix α α ℂ} (h : InversePair U Uᴴ) :
    d.gl (U ⊗ₖ 1) x = x ↔
      d.gl (fromBlocks (U ⊗ₖ 1) 0 0 (U ⊗ₖ 1)) (d.reindex (Equiv.prodSumDistrib ..) x) =
      d.reindex (Equiv.prodSumDistrib ..) x := by
  rw [d.gl_reindex_of_entries (h.kronecker InversePair.one) (Equiv.prodSumDistrib ..)]
  · exact (d.isometry_reindex _).injective.eq_iff.symm
  · rintro ⟨i, p|p⟩ ⟨j, q|q⟩ <;> simp [kroneckerMap_apply, Matrix.one_apply]

/-- Projections via the grading preserve exact Maxwell symmetry. -/
lemma Maxwell.splitGrade [Finite ι] [Finite κ] {x : d.Pad (ι ⊕ κ)} (hx : Maxwell x) :
    Maxwell (d.splitGrade x).1 ∧ Maxwell (d.splitGrade x).2 := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  constructor <;> apply maxwell_of_fixed <;> intro α _ _ U h
  all_goals
    have e := congrArg d.splitGrade ((fixed_sum_iff _ h).mp (hx.fixed h))
    rw [d.splitGrade_gl (h.kronecker InversePair.one) (h.kronecker InversePair.one), d.splitGrade_tensorRows] at e
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e

lemma Maxwell.tensor [Finite ι] [Finite κ] {x : d.Pad ι} {y : d.Pad κ}
    (hx : Maxwell x) (hy : Maxwell y) : Maxwell (d.tensor x y) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  apply maxwell_of_fixed
  intro α _ _ U h
  apply (fixed_sum_iff _ h).mpr
  have e : d.reindex (Equiv.prodSumDistrib α ι κ) (d.tensorRows fun _ => d.tensor x y) =
      d.tensor (d.tensorRows fun _ => x) (d.tensorRows fun _ => y) := by
    apply d.address_injective
    simp [Finset.prod_mul_distrib]
  rw [e, d.gl_tensor (h.kronecker InversePair.one) (h.kronecker InversePair.one),
    hx.fixed h, hy.fixed h]

lemma maxwell_tensor_iff [Finite ι] [Finite κ] {x : d.Pad ι} {y : d.Pad κ} :
    Maxwell (d.tensor x y) ↔ Maxwell x ∧ Maxwell y :=
  ⟨fun h => by simpa only [d.splitGrade_tensor] using h.splitGrade, fun ⟨hx, hy⟩ => hx.tensor hy⟩

lemma maxwell_reindex_iff [Finite ι] [Finite κ] (x : d.Pad ι) (e : ι ≃ κ) :
    Maxwell (d.reindex e x) ↔ Maxwell x :=
  ⟨fun h => by simpa only [d.reindex_symm] using h.reindex e.symm, fun h => h.reindex e⟩

lemma maxwell_tensorFamily_iff [Finite α] {ι : α → Type} [∀ i, Finite (ι i)] (x : ∀ i, d.Pad (ι i)) :
    Maxwell (d.tensorFamily x) ↔ ∀ i, Maxwell (x i) := by
  constructor
  · intro h i
    rw [d.tensorFamily_splitAt x i, maxwell_reindex_iff, maxwell_tensor_iff] at h
    exact h.1
  revert α
  apply @Circuit.nary_induction_fin
  · intros
    exact Maxwell.of_empty _
  intro α _ _ i ih ι _ x hx
  rw [d.tensorFamily_splitAt x i, maxwell_reindex_iff, maxwell_tensor_iff]
  exact ⟨hx i, ih _ fun j => hx j⟩

lemma maxwell_tensorRows_iff [Finite α] [Finite ι] (x : α → d.Pad ι) :
    Maxwell (d.tensorRows x) ↔ ∀ i, Maxwell (x i) := by
  rw [tensorRows, maxwell_reindex_iff, maxwell_tensorFamily_iff]

lemma maxwell_tensorScalars_iff [Finite α] (x : α → d.Pad Unit) :
    Maxwell (d.tensorScalars x) ↔ ∀ i, Maxwell (x i) := by
  rw [tensorScalars, maxwell_reindex_iff, maxwell_tensorFamily_iff]

lemma Maxwell.chord [Finite ι] {x y : d.Pad ι} (hx : Maxwell x) (hy : Maxwell y) (t : I) :
    Maxwell (CAT.chord x y t) := by
  let := Fintype.ofFinite ι
  constructor
  intro _ α _ _ U h
  rw [d.tensorRows_chord (fun _ => x) (fun _ => y),
    (d.isometry_gl (h.kronecker InversePair.one)).map_chord, hx.fixed h, hy.fixed h]

omit [GLAction] [Ready] in
lemma dist_sq_power (d : Microstates) [Finite ι] (x y : d.Pad ι) (α : Type) [Fintype α] :
    dist (d.tensorRows fun _ : α => x) (d.tensorRows fun _ => y) ^ 2 =
    Fintype.card α * dist x y ^ 2 := by simp [d.sq_tensorRows]

lemma Maxwell.wCenter [Finite ι] {f : C(Circle, d.Pad ι)} (h : ∀ z, Maxwell (f z)) :
    Maxwell (CAT.wCenter f) := by
  let := Fintype.ofFinite ι
  constructor
  intro _ α _ _ U hh
  let g : C(Circle, d.Pad (α × ι)) := ⟨_, d.continuous_tensorRows (fun _ => f.continuous)⟩
  rw [d.tensorRows_wCenter (fun _ => f) g (fun _ => rfl)]
  exact (d.wMap_gl (hh.kronecker InversePair.one)).map g g fun z => (h z).fixed hh

lemma isClosed_maxwell (d : Microstates) [Finite ι] :
    IsClosed {x : d.Pad ι | Maxwell x} := by
  let := Fintype.ofFinite ι
  rw [isClosed_iff_frequently]
  intro x hx
  constructor
  intro _ α _ _ U h
  have g : Continuous fun x : d.Pad ι => d.tensorRows fun _ : α => x :=
    d.continuous_tensorRows fun _ => continuous_id
  exact isClosed_iff_frequently.mp
    (isClosed_eq ((d.isometry_gl (h.kronecker InversePair.one)).continuous.comp g) g) x
    (hx.mono fun y (hy : Maxwell y) => hy.fixed h)

/-- Every Maxwell state is invariant under rotation by a scalar phase. -/
lemma Maxwell.phase [Finite ι] [DecidableEq ι] {x : d.Pad ι}
    (hx : Maxwell x) (z : Circle) :
    d.gl ((z : ℂ) • 1) x = x := by
  let := Fintype.ofFinite ι
  let U := (z : ℂ) • (1 : Matrix Unit Unit ℂ)
  have h : InversePair U Uᴴ := by
    dsimp [U]
    rw [conjTranspose_smul, conjTranspose_one]
    exact InversePair.one.smul (by simp [← Circle.coe_inv_eq_conj])
  let e := Equiv.punitProd ι
  have eq : d.reindex e (d.tensorRows fun _ : Unit => x) = x := by
    apply d.address_injective
    simp [e]; rfl
  rw [← eq, d.gl_reindex_of_entries (h.kronecker InversePair.one) e, hx.fixed h]
  rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
  simp [U, e, kroneckerMap_apply]

lemma Maxwell.fill [Finite ι] {f : C(Circle, d.Pad ι)} (h : ∀ z, Maxwell (f z))
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 1) :
    Maxwell (CAT.fill f z) := by
  rcases disk_cases hz with hin | ⟨w, rfl⟩
  · rw [fill_eq hin]; exact Maxwell.wCenter fun _ => h _
  · rw [fill_circle]; exact h _

/-- Continuous nearest-Maxwell-point projection, for use in lifting disks. -/
lemma exists_continuous_project_maxwell (d : Microstates) [Finite ι]
    (hne : ∃ x : d.Pad ι, Maxwell x) :
    ∃ p : d.Ambient ι → d.Pad ι, Continuous p ∧ (∀ z, Maxwell (p z)) ∧
      ∀ z x, Maxwell x → dist (p z).val z ≤ dist x.val z := by
  let s := Pad.val '' {x : d.Pad ι | Maxwell x}
  have hg : Geoconvex s := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t
    exact ⟨_, Maxwell.chord hx hy t, Pad.val_chord ..⟩
  have hc : IsComplete s :=
    (Pad.isometry_val.isClosedEmbedding.isClosedMap _ (d.isClosed_maxwell)).isComplete
  have h := hg.projects hc (Set.Nonempty.image Pad.val (show Set.Nonempty _ from hne))
  choose p hp hq using fun z => (h z).mem
  refine ⟨p, LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_), hp, ?_⟩
  · intro a b
    rw [← Pad.dist_val, hq, hq, NNReal.coe_one, one_mul]
    exact (h a).contract (h b)
  intro z x hx
  rw [hq, dist_comm, dist_comm x.val]
  exact (h z).dist_le ⟨_, hx, rfl⟩

/-! ### Single-wire test -/

lemma single_fixed_iff [Fintype α] [DecidableEq α]
    (x : d.Pad Unit) {U : Matrix α α ℂ} (h : InversePair U Uᴴ) :
    d.gl U (d.tensorScalars fun _ => x) = (d.tensorScalars fun _ => x) ↔
      d.gl (U ⊗ₖ 1) (d.tensorRows fun _ => x) = d.tensorRows fun _ => x := by
  let e := (Equiv.prodPUnit α : α × Unit ≃ α)
  rw [d.single_prod, d.gl_reindex_of_entries (h.kronecker InversePair.one) e,
    (d.isometry_reindex e).injective.eq_iff]
  rintro ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
  simp [e, kroneckerMap_apply]

lemma Maxwell.fixed_single [Fintype α] [DecidableEq α]
    {x : d.Pad Unit} (hx : Maxwell x) {U : Matrix α α ℂ} (h : InversePair U Uᴴ) :
    d.gl U (d.tensorScalars fun _ => x) = d.tensorScalars fun _ => x :=
  (single_fixed_iff x h).mpr (hx.fixed h)

lemma maxwell_unit_iff (x : d.Pad Unit) :
    Maxwell x ↔ ∀ (α : Type) [Fintype α] [DecidableEq α]
      (U : Matrix α α ℂ), InversePair U Uᴴ →
        d.gl U (d.tensorScalars fun _ => x) = d.tensorScalars fun _ => x :=
  ⟨fun hx _ _ _ _ h => hx.fixed_single h, fun hx =>
    maxwell_of_fixed _ fun _ h => (single_fixed_iff _ h).mp (hx _ _ h)⟩

/-! ## Producing Maxwell points by minimax

Each single-wire candidate `x` is tested against rotations of a reference
`w` on any number of wires. Minimize the squared worst-case distance per
wire (exists by completeness and the CAT inequality).

Suppose a power `x^α` of the minimizer is moved by some rotation of its
`α` wires. The midpoint array then passes *all* tests by a uniform strict
margin, in a natural sense: to test against a rotation on `β` wires, measure
distance-squared per wire on the rectangle `β × α`, with rows vs columns.
The margin follows from CAT and consideration of power `x^(β × α)`.

Retract this array to a single wire that does just as well on all tests
at once — a contradiction. Retraction just uses the 1-Lipschitz grading
map back to product states (peeling off one wire at a time), which
commutes with replication. No claim here that the retraction is canonical.
-/

namespace Minimax

section
omit [Ready] [GLAction]

private def copy (α : Type) [Finite α] (x : d.Pad Unit) : d.Pad α :=
  d.tensorScalars fun _ => x

private lemma dist_copy [Fintype α] (x y : d.Pad Unit) :
    dist (copy α x) (copy α y) ^ 2 = Fintype.card α * dist x y ^ 2 := by simp [copy, d.sq_tensorScalars]

private lemma continuous_copy [Finite α] : Continuous (copy α (d := d)) :=
  d.continuous_tensorScalars (fun _ => continuous_id)

private lemma copy_chord [Finite α] (x y : d.Pad Unit) (t : I) :
    copy α (chord x y t) = chord (copy α x) (copy α y) t :=
  d.tensorScalars_chord _ _ _

/-- Columns repeat `z`. -/
private def cols (α : Type) [Finite α] [Finite β] (z : d.Pad β) : d.Pad (β × α) :=
  d.reindex (Equiv.prodComm ..) (d.tensorRows fun _ => z)

/-- Squared distance on the rectangle `β × α`: in one state each column
is `z`, in the other each row is `x`. -/
private def gap [Finite α] [Finite β] (x : d.Pad α) (z : d.Pad β) : ℝ :=
  dist (cols α z) (d.tensorRows fun _ => x) ^ 2

private lemma gap_unit [Finite β] (x : d.Pad Unit) (z : d.Pad β) :
    gap x z = dist z (copy β x) ^ 2 := by
  have : d.reindex (Equiv.prodPUnit ..) (cols Unit z) = z := by
    apply d.address_injective
    simp [cols]; rfl
  rw [gap, ← d.dist_reindex (Equiv.prodPUnit ..), this, copy, d.single_prod]

private lemma gap_reindex [Fintype α] [Fintype β] [Fintype ι]
    (e : α ≃ ι) (x : d.Pad α) (z : d.Pad β) :
    gap (d.reindex e x) z = gap x z := by
  let e' := Equiv.prodCongr (.refl β) e
  have h : d.reindex e' (cols α z) = cols ι z := by
    apply d.address_injective
    simp [cols]
    rw [← e.prod_comp]
    rfl
  have g : d.reindex e' (d.tensorRows fun _ => x) = d.tensorRows fun _ => d.reindex e x := by
    apply d.address_injective
    simp [e']
  rw [gap, gap, ← h, ← g, d.dist_reindex]

private lemma gap_splitGrade [Fintype α] [Fintype β] [Fintype ι]
    (x : d.Pad (α ⊕ ι)) (z : d.Pad β) :
    gap (d.splitGrade x).1 z + gap (d.splitGrade x).2 z ≤ gap x z := by
  let e := Equiv.prodSumDistrib β α ι
  have he : d.reindex e (cols (α ⊕ ι) z) = d.tensor (cols α z) (cols ι z) := by
    apply d.address_injective
    simp [cols, Fintype.prod_sum_type]
    rfl
  conv_rhs => rw [gap, ← d.dist_reindex e]
  refine le_trans ?_ (d.sq_splitGrade _ _)
  rw [he, d.splitGrade_tensor, d.splitGrade_tensorRows]
  exact le_rfl

private lemma retract [Fintype α] (dummy : d.Pad Unit) (y : d.Pad α) :
    ∃ x : d.Pad Unit, ∀ {β : Type} [Fintype β] (z : d.Pad β),
      Fintype.card α * dist z (copy β x) ^ 2 ≤ gap y z := by
  revert α
  apply @Circuit.nary_induction
  · intro α _ _ y
    refine ⟨dummy, ?_⟩
    intros; simp [gap]
  intro α _ _ i ih y
  let ι := {j // j ≠ i}
  let e : α ≃ ι ⊕ Unit := (Equiv.optionSubtypeNe i).symm.trans (.optionEquivSumPUnit _)
  let p := d.splitGrade (d.reindex e y)
  obtain ⟨x, hx⟩ := ih p.1
  let n : ℝ := Fintype.card ι
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hn' : 0 < n+1 := by positivity
  let t : I := ⟨1 / (n+1), by positivity, (div_le_one hn').mpr (by linarith only [hn])⟩
  have ht : (n+1)*(t : ℝ) = 1 := mul_one_div_cancel hn'.ne'
  have ht' : (n+1)*(1-(t : ℝ)) = n := by rw [mul_sub, ht]; ring
  refine ⟨chord x p.2 t, ?_⟩
  intro β _ z
  rw [copy_chord, Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit, Nat.cast_add,
    Nat.cast_one, ← gap_reindex e y z]
  refine le_trans ?_ (gap_splitGrade _ _)
  change (n+1)*_ ≤ gap p.1 z + gap p.2 z
  refine le_trans (mul_le_mul_of_nonneg_left (cn _ _ _ _) hn'.le) ?_
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  have ht1 : 0 ≤ 1-(t : ℝ) := sub_nonneg.mpr t.property.2
  rw [mul_sub, mul_add, ← mul_assoc (n+1), ← mul_assoc (n+1) (t : ℝ), ht', ht, one_mul,
    gap_unit]
  exact (sub_le_self _ (by positivity)).trans (add_le_add (hx _) le_rfl)

end

/-- Joint target: beat `R` on all tests against `w`. -/
private def Strong (w x : d.Pad Unit) (R : ℝ) : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] {U : Matrix α α ℂ},
    InversePair U Uᴴ →
    dist (d.gl U (copy α w)) (copy α x) ^ 2 ≤ Fintype.card α * R

private lemma Strong.self {w x : d.Pad Unit} {R : ℝ}
    (h : Strong w x R) : dist w x ^ 2 ≤ R := by
  have h1 : InversePair (1 : Matrix Unit Unit ℂ) (1 : Matrix Unit Unit ℂ)ᴴ := by
    rw [conjTranspose_one]; exact InversePair.one
  simpa [d.gl_one, dist_copy] using h h1

omit [GLAction] in
private lemma Strong.mono {w x : d.Pad Unit} {R R' : ℝ} (h : Strong w x R)
    (le : R ≤ R') : Strong w x R' :=
  fun g => (h g).trans (mul_le_mul_of_nonneg_left le (by positivity))

omit [GLAction] in
private lemma Strong.transfer {w x : d.Pad Unit} {R : ℝ} (h : Strong w x R) (y : d.Pad Unit) :
    Strong w y (2*R + 2*dist x y ^ 2) := by
  intro α _ _ U g
  calc
   _ ≤ 2 * dist (d.gl U (copy α w)) (copy α x) ^ 2 + 2 * dist (copy α x) (copy α y) ^ 2 := by
        refine (pow_le_pow_left₀ dist_nonneg (dist_triangle _ (copy α x) _) _).trans ?_
        linear_combination sq_nonneg (dist (d.gl U (copy α w)) (copy α x) -
          dist (copy α x) (copy α y))
   _ ≤ _ := by rw [dist_copy]; linear_combination 2 * h g

omit [GLAction] in
private lemma closed_strong (w : d.Pad Unit) :
    IsClosed {p : d.Pad Unit × ℝ | Strong w p.1 p.2} := by
  rw [isClosed_iff_frequently]
  intro p hp α _ _ U g
  have htest : IsClosed {q : d.Pad Unit × ℝ |
      dist (d.gl U (copy α w)) (copy α q.1) ^ 2 ≤ Fintype.card α * q.2} :=
    isClosed_le ((continuous_const.dist (continuous_copy.comp continuous_fst)).pow _)
      (continuous_const.mul continuous_snd)
  exact isClosed_iff_frequently.mp htest p (hp.mono fun _ h => h g)

private lemma Strong.minimum {w : d.Pad Unit} {R : ℝ} (hw : Strong w w R) :
    ∃ x r, Strong w x r ∧ ∀ x' r', Strong w x' r' → r ≤ r' := by
  let f (x : d.Pad Unit) := sInf {r : ℝ | Strong w x r}
  have iff (x : d.Pad Unit) (r : ℝ) : Strong w x r ↔ f x ≤ r := by
    have hc : IsClosed {s : ℝ | Strong w x s} :=
      (closed_strong w).preimage (continuous_const.prodMk continuous_id)
    have hb : BddBelow {s : ℝ | Strong w x s} :=
      ⟨_, fun _ h => Strong.self h⟩
    exact ⟨fun h => csInf_le hb h,
      Strong.mono (hc.csInf_mem ⟨_, hw.transfer x⟩ hb)⟩
  have hf (x : d.Pad Unit) : Strong w x (f x) := (iff x _).mpr le_rfl
  have hq : Quad Set.univ f := by
    intro a _ b _ t
    rw [← iff]
    intro α _ _ U g
    rw [copy_chord]
    refine (cn _ _ _ _).trans ?_
    rw [dist_copy a b]
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : 0 ≤ 1-(t : ℝ) := sub_nonneg.mpr t.property.2
    linear_combination (1-(t : ℝ)) * hf a g + (t : ℝ) * hf b g
  have hb : BddBelow (f '' Set.univ) := by
    use 0
    rintro _ ⟨x, _, rfl⟩
    exact (sq_nonneg _).trans (Strong.self (hf x))
  have hc (r : ℝ) : IsClosed {x ∈ Set.univ | f x ≤ r} := by
    simp only [Set.mem_univ, true_and, ← iff]
    exact (closed_strong w).preimage (continuous_id.prodMk continuous_const)
  obtain ⟨x, _, hm⟩ :=
    hq.exists_min (by intro _ _ _ _ _; trivial) isClosed_univ.isComplete ⟨w, trivial⟩ hb hc
  exact ⟨x, _, hf x, fun y s h => (hm (Set.mem_univ y)).trans ((iff _ _).mp h)⟩

private lemma Strong.both [Fintype α] [DecidableEq α]
    {w x : d.Pad Unit} {r : ℝ} (h : Strong w x r)
    {V U : Matrix α α ℂ} (hv : InversePair V Vᴴ) (hu : InversePair U Uᴴ) :
    dist (d.gl V (copy α w)) (d.gl U (copy α x)) ^ 2 ≤ Fintype.card α * r := by
  rw [← (d.isometry_gl hu.symm).dist_eq, ← d.gl_mul hu.symm hu, hu.left, d.gl_one,
    ← d.gl_mul hu.symm hv]
  apply h
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  exact hu.symm.mul hv

private lemma Strong.gap [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {w x : d.Pad Unit} {r : ℝ} (h : Strong w x r)
    {V : Matrix β β ℂ} {U : Matrix α α ℂ} (hv : InversePair V Vᴴ) (hu : InversePair U Uᴴ) :
    gap (d.gl U (copy α x)) (d.gl V (copy β w)) ≤ (Fintype.card β * Fintype.card α : ℝ) * r := by
  have row : d.tensorRows (fun _ : β => d.gl U (copy α x)) =
      d.gl (1 ⊗ₖ U) (copy (β × α) x) := by
    rw [← d.gl_one_kron_tensorRows hu (fun _ => copy α x)]
    congr 1
    apply d.address_injective
    simp [copy, Fintype.prod_prod_type]
  have col : cols α (d.gl V (copy β w)) = d.gl (V ⊗ₖ 1) (copy (β × α) w) := by
    let e := Equiv.prodComm α β
    have e1 : copy (β × α) w = d.reindex e (d.tensorRows fun _ => copy β w) := by
      apply d.address_injective
      simp [copy, Fintype.prod_prod_type]
      rw [Finset.prod_comm]
      rfl
    rw [e1, d.gl_reindex_of_entries (InversePair.one.kronecker hv) e]
    · rw [d.gl_one_kron_tensorRows hv]
      rfl
    · rintro ⟨a, b⟩ ⟨a', b'⟩
      simp [e, kroneckerMap_apply, mul_comm]
  rw [Minimax.gap, row, col, ← Nat.cast_mul, ← Fintype.card_prod]
  apply Strong.both h
  · rw [conjTranspose_kronecker, conjTranspose_one]; exact hv.kronecker InversePair.one
  · rw [conjTranspose_kronecker, conjTranspose_one]; exact InversePair.one.kronecker hu

private lemma maxwell_of_minimum {w x : d.Pad Unit} {r : ℝ}
    (h : Strong w x r) (hm : ∀ y s, Strong w y s → r ≤ s) :
    Maxwell x := by
  rw [maxwell_unit_iff]
  intro α _ _ U hu
  rcases isEmpty_or_nonempty α with hem | hne
  · exact Subsingleton.elim _ _
  let a := d.gl U (copy α x)
  let b := copy α x
  let n : ℝ := Fintype.card α
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let δ := dist a b ^ 2 / (4 * n)
  have hd : δ * (4 * n) = dist a b ^ 2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨y, hy⟩ := retract x (chord a b halfTime)
  suffices s : Strong w y (r-δ) by
    change a = b
    apply dist_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [← hd]
    have : δ = 0 := le_antisymm (by linarith only [hm _ _ s]) (by unfold δ; positivity)
    rw [this, zero_mul]
  intro β _ _ V hv
  apply le_of_mul_le_mul_left _ hn
  refine (hy (d.gl V (copy β w))).trans ?_
  have h1 : InversePair (1 : Matrix α α ℂ) (1 : Matrix α α ℂ)ᴴ := by
    rw [conjTranspose_one]; exact InversePair.one
  let z := d.gl V (copy β w)
  have ha : gap a z ≤ (Fintype.card β * n) * r := h.gap hv hu
  have hb : gap b z ≤ (Fintype.card β * n) * r := by
    rw [← d.gl_one b]; exact h.gap hv h1
  rw [gap, d.tensorRows_chord (fun _ => a) (fun _ => b)]
  refine (cn _ _ _ _).trans ?_
  rw [d.dist_sq_power, coe_halfTime]
  change (1-1/2)*gap a z + 1/2*gap b z - _ ≤ _
  linear_combination ha / 2 + hb / 2 + (Fintype.card β : ℝ) * hd / 4

end Minimax

/-- Maxwell approximation from a mean-square displacement bound per wire on
all tensor powers. -/
lemma exists_maxwell (d : Microstates) (x : d.Pad Unit) (R : ℝ)
    (h : ∀ (α : Type) [Fintype α] [DecidableEq α] (U : Matrix α α ℂ), InversePair U Uᴴ →
      dist (d.gl U (d.tensorScalars fun _ => x)) (d.tensorScalars fun _ => x) ^ 2 ≤ Fintype.card α * R) :
    ∃ y, Maxwell y ∧ dist x y ^ 2 ≤ R := by
  have hs : Minimax.Strong x x R := fun g => h _ _ g
  obtain ⟨y, s, hy, hm⟩ := hs.minimum
  exact ⟨y, Minimax.maxwell_of_minimum hy hm, hy.self.trans (hm _ _ hs)⟩

end OAI.NumberTheory.Transcendence.Schanuel.Microstates
