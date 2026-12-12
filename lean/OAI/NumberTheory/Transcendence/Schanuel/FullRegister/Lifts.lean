module

public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Liftable
public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Action
public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Operations
public import OAI.NumberTheory.Transcendence.Schanuel.Return.Stability
public import OAI.NumberTheory.Transcendence.Schanuel.Register.PushPull
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Blocks
import OAI.NumberTheory.Transcendence.Schanuel.Register.BasisChange

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Growth CAT Filter
open scoped unitInterval

variable {ι α β : Type} {M : DigitScale ι} [StateSpace.Facts]

namespace FullRegister

variable [Finite α] [Finite β]

/-- Variable chord, as in `Pairs.geo`. -/
lemma Pairs.vgeo [Microstates.RepDistance] {x y : FullRegister M α} {z w : M.Micro α} (hx : Pairs x z)
    (hy : Pairs y w) (t : ι → I) :
    Pairs (x.vgeo y t) (fun i => chord (z i) (w i) (t i)) := by
  rw [pairs_iff (x.represents.vgeo y.represents t)]
  refine (hx.negligible.add hy.negligible).bound_dist (.of_forall fun i => ?_)
  rw [Microstates.Pad.val_chord, StateFamily.vgeo, (M.isometry_inset i).map_chord]
  refine (dist_chord_le ..).trans (add_le_add ?_ ?_)
  · exact mul_le_of_le_one_left dist_nonneg (sub_le_self _ (t i).2.1)
  · exact mul_le_of_le_one_left dist_nonneg (t i).2.2

variable [Microstates.Ready]

lemma Liftable.congr_sq {x y : FullRegister M α} (hx : Liftable x)
    (h : LimitState.sq x y = 0) : Liftable y :=
  let ⟨_, hz, hw⟩ := hx
  ⟨_, hz.of_sq h, hw⟩

variable [Microstates.GLAction]

/-- Closedness for the scaled squared distance. -/
lemma liftable_of_approx (x : FullRegister M α)
    (h : ∀ ε > (0 : ℝ), ∃ y : FullRegister M α,
      Liftable y ∧ LimitState.sq y x ≤ algebraMap ℝ _ ε) :
    Liftable x := by
  obtain ⟨_, ⟨_, -, hx⟩, -⟩ := h 1 one_pos
  choose p _ pm pn using fun i => (M.microstates i).exists_continuous_project_maxwell ⟨_, hx i⟩
  let v i := M.inset i (x.rep i)
  refine ⟨fun i => p i (v i), ?_, fun i => pm i _⟩
  unfold Pairs Scale.Negligible
  refine le_antisymm ?_ (M.eval_nonneg (.of_forall fun _ => sq_nonneg _))
  have e : trim M.U (fun _ => 0) = 0 := by simp
  rw [← e]
  refine trim_gap ?_
  intro ε hε
  rw [e, zero_add]
  obtain ⟨y, ⟨z, hy, hz⟩, he⟩ := h ε hε
  have hv : M.toScale.Negligible (fun i => dist (v i) (v i)) := by simp [Scale.negligible_zero]
  have hy' : M.eval (fun i => dist (z i).val (v i) ^ 2) ≤ algebraMap ℝ _ ε := by
    apply (hy.negligible.dist_sub_dist hv).sub_le
    simp only [v, DigitScale.dist_inset]
    exact he
  refine le_trans ?_ hy'
  exact M.eval_mono (.of_forall fun i =>
    pow_le_pow_left₀ dist_nonneg (pn i (v i) _ (hz i)) 2)

variable [Microstates.RepDistance]

/-- Lift a hasContinuousRep family pointwise and continuously. -/
lemma lift_clouded {K : Type*} [TopologicalSpace K] [Nonempty K]
    {x : (ι → K) → FullRegister M α} (h : HasContinuousRep x)
    (hx : ∀ z, Liftable (x z)) :
    ∃ u : ∀ i, C(K, (M.microstates i).Pad α), (∀ i z, Microstates.Maxwell (u i z)) ∧
      ∀ z, Pairs (x z) (fun i => u i (z i)) := by
  inhabit K
  obtain ⟨_, -, hm⟩ := hx default
  choose p pc pm pn using fun i => (M.microstates i).exists_continuous_project_maxwell ⟨_, hm i⟩
  obtain ⟨f, hf, -, hs⟩ := h
  refine ⟨fun i => ⟨_, (pc i).comp ((M.isometry_inset i).continuous.comp (hf i))⟩,
    (fun i _ => pm i _), fun z => ?_⟩
  obtain ⟨_, hp, hq⟩ := hx z
  rw [pairs_iff (hs z)]
  exact (hp.tracks (hs z)).bound_dist (.of_forall fun i => pn i _ _ (hq i))

/-- Disk closure. -/
lemma liftable_of_rim {x : (ι → ClosedUnitDisc) → FullRegister M α} (d : Disc x)
    (hx : ∀ z, Liftable (x (rim z))) (z) : Liftable (x z) :=
  let ⟨u, hm, hp⟩ := lift_clouded d.hasContinuousRep.on_rim hx
  ⟨_, pairs_fill d u hp z, fun i => Microstates.Maxwell.fill (hm i) (z i).property⟩

lemma Liftable.geo {x y : FullRegister M α} (hx : Liftable x) (hy : Liftable y) (t : I) :
    Liftable (x.geo y t) :=
  let ⟨_, p, u⟩ := hx
  let ⟨_, q, v⟩ := hy
  ⟨_, p.geo q t, fun i => (u i).chord (v i) _⟩

lemma Liftable.vgeo {x y : FullRegister M α} (hx : Liftable x) (hy : Liftable y) (t : ι → I) :
    Liftable (x.vgeo y t) :=
  let ⟨_, p, u⟩ := hx
  let ⟨_, q, v⟩ := hy
  ⟨_, p.vgeo q t, fun i => (u i).chord (v i) _⟩

lemma Liftable.reindex {x : FullRegister M α} (hx : Liftable x) (e : α ≃ β) :
    Liftable (Register.reindex e x) :=
  let ⟨_, p, u⟩ := hx
  ⟨_, p.reindex e, fun i => (u i).reindex e⟩

lemma Liftable.pair {x : FullRegister M α} {y : FullRegister M β} (hx : Liftable x) (hy : Liftable y) :
    Liftable (Register.pair x y) :=
  let ⟨_, p, u⟩ := hx
  let ⟨_, q, v⟩ := hy
  ⟨_, p.pair q, fun i => (u i).tensor (v i)⟩

lemma liftable_pair_iff {x : FullRegister M α} {y : FullRegister M β} :
    Liftable (Register.pair x y) ↔ Liftable x ∧ Liftable y := by
  refine ⟨?_, fun h => h.1.pair h.2⟩
  rintro ⟨_, p, u⟩
  exact ⟨⟨_, p.splitGrade_pair.1, fun i => (u i).splitGrade.1⟩, ⟨_, p.splitGrade_pair.2, fun i => (u i).splitGrade.2⟩⟩

lemma Liftable.lineup {x : α → FullRegister M Unit} (hx : ∀ i, Liftable (x i)) :
    Liftable (Register.lineup x) := by
  choose z p u using hx
  exact ⟨_, Pairs.lineup p, fun i => (Microstates.maxwell_tensorScalars_iff _).mpr (fun j => u j i)⟩

end FullRegister

/-! ## Grading -/

open MovingFlags

namespace Register

variable {B : ScaledFamily ι} {n : ι → ℕ}

omit [StateSpace.Facts] in
lemma tile_bus : Tile (fun i => (ComplexDigits.binary (n i) α β).toEquiv) :=
  fun _ => GoodChart.of_addEquiv _

variable [Finite α] [Finite β]

/-- Read the first block of a tray by grading. -/
def gradeLeft (x : Register B n (α ⊕ β)) : Register B n α :=
  LimitState.gradeQuotient (fun _ => (ComplexDigits.binary ..).toEquiv) x

/-- The second block by grading. -/
def gradeRight (x : Register B n (α ⊕ β)) : Register B n β :=
  LimitState.gradeKernel (fun _ => (ComplexDigits.binary ..).toEquiv) x

variable [DecidableEq α] [DecidableEq β]

lemma le_gradeLeft {x : Register B n (α ⊕ β)} {y : Register B n α} :
    y ≤ gradeLeft x ↔
      Arrow ((1 : Matrix (α ⊕ β) (α ⊕ β) _).submatrix id Sum.inl) y x := by
  rw [gradeLeft, LimitState.le_gradeQuotient tile_bus]
  refine LimitState.map_near (.of_eventually ?_)
  filter_upwards
    [q_restrict n (1 : Matrix (α ⊕ β) (α ⊕ β) (UltraGerm B.U ℂ)) Sum.inl Function.injective_id,
     q_one (α := α ⊕ β) B.U n] with i h h1 p
  rw [h1] at h
  exact funext (fun a => h p p a (fun _ => rfl) (fun b hb => (hb ⟨_, rfl⟩).elim))

lemma gradeRight_le {x : Register B n (α ⊕ β)} {y : Register B n β} :
    gradeRight x ≤ y ↔
      Arrow ((1 : Matrix (α ⊕ β) (α ⊕ β) _).submatrix Sum.inr id) x y := by
  rw [gradeRight, LimitState.gradeKernel_le tile_bus]
  refine LimitState.map_near (.of_eventually ?_)
  filter_upwards
    [q_restrict n (1 : Matrix (α ⊕ β) (α ⊕ β) (UltraGerm B.U ℂ)) id Sum.inr_injective,
     q_one (α := α ⊕ β) B.U n] with i h h1 p
  rw [h1] at h
  funext a
  apply h _ p a (fun _ => rfl)
  rintro (b | b) hb
  · exact Or.inl rfl
  · exact (hb ⟨b, rfl⟩).elim

end Register

namespace FullRegister

variable [Microstates.RepDistance] [Finite α] [Finite β]
  {x : FullRegister M (α ⊕ β)} {z : M.Micro (α ⊕ β)}

lemma Pairs.leftGrade (hx : Pairs x z) :
    Pairs (Register.gradeLeft x) (fun i => ((M.microstates i).splitGrade (z i)).1) := by
  rw [Register.gradeLeft, pairs_iff (x.represents.gradeQuotient Register.tile_bus)]
  exact (hx.negligible.symm.bound_dist
    (.of_forall fun i => (M.microstates i).dist_embed_leftGrade (x.rep i) (z i))).symm

lemma Pairs.rightGrade (hx : Pairs x z) :
    Pairs (Register.gradeRight x) (fun i => ((M.microstates i).splitGrade (z i)).2) := by
  rw [Register.gradeRight, pairs_iff (x.represents.gradeKernel Register.tile_bus)]
  exact (hx.negligible.symm.bound_dist
    (.of_forall fun i => (M.microstates i).dist_embed_rightGrade (x.rep i) (z i))).symm

variable [Microstates.Ready] [Microstates.GLAction]

lemma Liftable.gradeLeft (hx : Liftable x) : Liftable (Register.gradeLeft x) :=
  let ⟨_, p, u⟩ := hx
  ⟨_, p.leftGrade, fun i => (u i).splitGrade.1⟩

lemma Liftable.gradeRight (hx : Liftable x) : Liftable (Register.gradeRight x) :=
  let ⟨_, p, u⟩ := hx
  ⟨_, p.rightGrade, fun i => (u i).splitGrade.2⟩

end FullRegister

/-! ## Obtaining meet/join as grading of a push -/

open Growth.LimitState

namespace Register

variable [Fintype α] [DecidableEq α]

/-- Shear for reading comparator as push + grading. -/
def comparator (M : DigitScale ι) (α : Type) [DecidableEq α] :
    Matrix (α ⊕ α) (α ⊕ α) (UltraGerm M.U ℂ) := Matrix.fromBlocks 1 0 1 1

omit [StateSpace.Facts] in
lemma smallGL_comparator (M : DigitScale ι) (α : Type) [Fintype α] [DecidableEq α] :
    M.SmallGL (comparator M α)
      (Matrix.fromBlocks 1 0 (-1) 1) := by
  have h₁ : M.Small (1 : Matrix α α (UltraGerm M.U ℂ)) := LogScale.All.sub_one
  have h (g : Matrix α α (UltraGerm M.U ℂ)) (hg : M.Small g) :
      M.Small (Matrix.fromBlocks 1 0 g 1 : Matrix (α ⊕ α) (α ⊕ α) _) := by
    rintro (i | i) (j | j)
    · exact h₁ i j
    · exact M.K.log.good_zero
    · exact hg i j
    · exact h₁ i j
  exact ⟨InversePair.lower _, h _ h₁, h _ h₁.neg⟩

variable [DigitScale.Facts] {n : ι → ℕ}

variable {x y : Register M.toScaledFamily n α}

lemma comparator_inf (hx : Band 0 1 x) (hy : Band 0 1 y) :
    gradeLeft (push (comparator M α) (pair x y)) = x ⊓ y := by
  have e := band_pair.mpr ⟨hx, hy⟩
  apply eq_of_forall_le_iff
  intro z
  rw [le_inf_iff, le_gradeLeft, arrow_to_push (smallGL_comparator M α) e.lower,
    arrow_to_pair_aux (M.quasi_q ..)]
  · let f : Matrix (α ⊕ α) (α ⊕ α) (UltraGerm M.U ℂ) := Matrix.fromBlocks 1 0 (-1) 1
    have H : f * (1 : Matrix (α ⊕ α) (α ⊕ α) _).submatrix id Sum.inl =
        f.submatrix id Sum.inl := Matrix.mul_submatrix_one (Equiv.refl _) _ _
    rw [H]
    change Arrow 1 z x ∧ Arrow (-1) z y ↔ _
    rw [arrow_one, arrow_neg_iff, arrow_one]
  · exact fun i j => LogScale.All.sub_one i (.inl j)

lemma comparator_sup (hx : Band 0 1 x) (hy : Band 0 1 y) :
    gradeRight (push (comparator M α) (pair x y)) = x ⊔ y := by
  have e := band_pair.mpr ⟨hx, hy⟩
  apply eq_of_forall_ge_iff
  intro z
  rw [sup_le_iff, gradeRight_le, arrow_from_push_gl (smallGL_comparator M α) e.lower, arrow_from_pair]
  · let g : Matrix (α ⊕ α) (α ⊕ α) (UltraGerm M.U ℂ) := comparator M α
    have H : (1 : Matrix (α ⊕ α) (α ⊕ α) _).submatrix Sum.inr id * g =
        g.submatrix Sum.inr id := Matrix.one_submatrix_mul _ (Equiv.refl _) _
    rw [H]
    change Arrow 1 x z ∧ Arrow 1 y z ↔ _
    rw [arrow_one, arrow_one]
  · exact fun i j => LogScale.All.sub_one (.inr i) j

end Register

omit [StateSpace.Facts] in
lemma exists_inverse_lifts [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Type*} [Semiring A] {u : Ultrafilter ι}
    {g : Matrix β α (UltraGerm u A)} {h : Matrix α β (UltraGerm u A)}
    (e : InversePair g h) :
    ∃ G : ι → Matrix β α A, ∃ H : ι → Matrix α β A,
      matrixGerm u G = g ∧ matrixGerm u H = h ∧ ∀ i, InversePair (G i) (H i) := by
  classical
  obtain ⟨G, rfl⟩ := matrixGerm_surjective _ g
  obtain ⟨H, rfl⟩ := matrixGerm_surjective _ h
  have hu : ∀ᶠ i in u, InversePair (G i) (H i) := by
    have r := e.right
    have l := e.left
    rw [← matrixGerm_mul, ← matrixGerm_one, matrixGerm_eq] at r l
    filter_upwards [r, l] with _ r l using ⟨r, l⟩
  obtain ⟨j, hj⟩ := hu.exists
  let k (i : ι) := if InversePair (G i) (H i) then i else j
  refine ⟨fun i => G (k i), fun i => H (k i),
    matrixGerm_congr (hu.mono fun i hi => congrArg _ (ite_eq_left hi)),
    matrixGerm_congr (hu.mono fun i hi => congrArg _ (ite_eq_left hi)), fun i => ?_⟩
  dsimp only [k]
  split <;> assumption

/-! ## GL and lattice closures -/

namespace FullRegister

variable [Microstates.Ready] [Microstates.GLAction] [Microstates.Paired]

section

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}
  {x : FullRegister M α}

lemma Liftable.push (hx : Liftable x) (hb : Band 0 1 x) (e : M.SmallGL g h) :
    Liftable (Register.push g x) := by
  obtain ⟨_, p, u⟩ := hx
  obtain ⟨_, _, rfl, -, he⟩ := exists_inverse_lifts e.toInversePair
  exact ⟨_, p.push hb e, fun i => (u i).gl (he i)⟩

lemma Liftable.turn (hx : Liftable x) (hp : Padded x) (e : M.WideGL g h) :
    Liftable (turn g x) := by
  obtain ⟨_, p, u⟩ := hx
  obtain ⟨_, _, rfl, -, he⟩ := exists_inverse_lifts e.toInversePair
  exact ⟨_, p.turn hp e, fun i => (u i).gl (he i)⟩

end

variable [Microstates.RepDistance] [DigitScale.Facts] [Finite α] {x y : FullRegister M α}

lemma Liftable.inf (hx : Liftable x) (hy : Liftable y)
    (bx : Band 0 1 x) (by' : Band 0 1 y) :
    Liftable (x ⊓ y) := by
  classical
  let := Fintype.ofFinite α
  rw [← Register.comparator_inf bx by']
  exact ((hx.pair hy).push (Register.band_pair.mpr ⟨bx, by'⟩) (Register.smallGL_comparator ..)).gradeLeft

lemma Liftable.sup (hx : Liftable x) (hy : Liftable y)
    (bx : Band 0 1 x) (by' : Band 0 1 y) :
    Liftable (x ⊔ y) := by
  classical
  let := Fintype.ofFinite α
  rw [← Register.comparator_sup bx by']
  exact ((hx.pair hy).push (Register.band_pair.mpr ⟨bx, by'⟩) (Register.smallGL_comparator ..)).gradeRight

end FullRegister
end OAI.NumberTheory.Transcendence.Schanuel
