module

public import OAI.NumberTheory.RankCircuits.Frames.Round

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix MeasureTheory

variable {n : Type*} [Fintype n] [DecidableEq n]


open scoped Matrix.Norms.Frobenius

def Bounded (g : GL n ℝ) : Prop :=
  ‖g.val‖ ≤ radius (Fintype.card n) ∧
  ‖g⁻¹.val‖ ≤ radius (Fintype.card n) ∧
  1/2 ≤ |g.val.det| ∧ |g.val.det| ≤ 2

def slack (d : ℕ) : ℝ :=
  d * error d * (1 + (radius d : ℝ)^2)

def Follows (a g h : GL n ℝ) (u : GL n ℤ) : Prop :=
  ‖(a*g).val - (h*zg u).val‖ ≤ ‖a.val‖ * slack (Fintype.card n) ∧
  ‖(zg u).val‖ ≤ ‖a.val‖ * (radius (Fintype.card n) : ℝ)^2

def Ensemble (f : Fin (length (Fintype.card n)) → GL n ℝ) : Prop :=
  (∀ k, Bounded (f k)) ∧ ∀ a : GL n ℝ, |a.val.det| = 1 →
    ∃ σ : Equiv.Perm (Fin (length (Fintype.card n))),
      ∃ good : Set (Fin (length (Fintype.card n))),
        (1-5*error (Fintype.card n)) * length (Fintype.card n) ≤ Nat.card good ∧
        ∀ k ∈ good, ∃ u, Follows a (f k) (f (σ k)) u ∧ Follows a⁻¹ (f (σ k)) (f k) u⁻¹

local notation "d" => Fintype.card n

private theorem follows_of_close {a g h x y : GL n ℝ} {u : GL n ℤ}
    (hx : Bounded x) (hy : Bounded y)
    (gx : ‖g.val - x.val‖ ≤ d * error d) (hy' : ‖h.val - y.val‖ ≤ d * error d)
    (eq : a*x = y*zg u) :
    Follows a g h u := by
  have e0 := error_pos d
  have q : ‖(zg u).val‖ ≤ ‖a.val‖ * (radius d : ℝ)^2 := by
    rw [← show y⁻¹ * (a*x) = zg u by rw [eq]; simp,
      Units.val_mul, Units.val_mul]
    calc
      _ ≤ _ := norm_mul_le ..
      _ ≤ radius d * (‖a.val‖ * radius d) := by
        gcongr
        · exact hy.2.1
        · apply (norm_mul_le ..).trans
          gcongr
          exact hx.1
      _ = _ := by ring
  refine ⟨?_, q⟩
  have e : (a*g).val - (h*zg u).val =
      a.val * (g.val - x.val) - (h.val - y.val) * (zg u).val := by
    rw [mul_sub,sub_mul,← Units.val_mul, ← Units.val_mul,eq]
    simp only [Units.val_mul]
    abel
  rw [e]
  calc
    _ ≤ _ := norm_sub_le ..
    _ ≤ _ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
    _ ≤ ‖a.val‖ * (d * error d) + (d * error d) * (‖a.val‖ * (radius d : ℝ)^2) := by
      gcongr
    _ = _ := by unfold slack; ring

theorem entry_bound (A : Matrix n n ℝ) (i j : n) : |A i j| ≤ ‖A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,frob_sq]
  apply le_trans _ (Finset.single_le_sum _ (Finset.mem_univ i))
  · exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  · exact fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

open scoped Borel
variable [Nonempty n]

private theorem bounded {x : GL n ℝ} (h : x ∈ core) : Bounded x :=
  ⟨norm_bound h.1.2 h.2, norm_inv_bound h.1.1 h.2, h.2.2⟩

private abbrev Idx (n : Type*) [Fintype n] := n → n → Fin (bins (Fintype.card n))

private def scaleEntry (g : GL n ℝ) (i j : n) :=
  (g.val i j + radius d) / error d

private def cell (p : Idx n) : Set (GL n ℝ) :=
  core ∩ {g | ∀ i j, ⌊scaleEntry g i j⌋ = ((p i j).val : ℤ)}

private theorem measurable_cell (p : Idx n) : MeasurableSet (cell p) := by
  apply measurable_core.inter
  simp only [Int.floor_eq_iff, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  apply measurableSet_Ico.preimage (f := fun g => scaleEntry g i j)
  apply Continuous.measurable
  unfold scaleEntry
  exact (((continuous_apply (j,i)).comp openEmbedding_ambientVec.continuous).add
    continuous_const).div_const _

private theorem cells_disjoint : Pairwise (Function.onFun Disjoint (cell (n := n))) := by
  intro p q ne
  apply Set.disjoint_left.mpr
  intro g hp hq
  apply ne
  funext i j
  exact Fin.ext (Int.ofNat_inj.mp ((hp.2 i j).symm.trans (hq.2 i j)))

private theorem cells_union : (⋃ p : Idx n, cell p) = core := by
  apply (Set.iUnion_subset (fun p => Set.inter_subset_left)).antisymm
  intro g hg
  have ex (i j : n) : ∃ k : Fin (bins d), ⌊scaleEntry g i j⌋ = (k.val : ℤ) := by
    have e0 := error_pos d
    have b := abs_le.mp ((entry_bound g.val i j).trans (bounded hg).1)
    have low : 0 ≤ ⌊scaleEntry g i j⌋ :=
      Int.floor_nonneg.mpr (div_nonneg (by linarith) e0.le)
    have high : ⌊scaleEntry g i j⌋ < (bins d : ℤ) := by
      rw [Int.floor_lt,scaleEntry, div_lt_iff₀ e0, bins]
      push_cast
      have key : (256:ℝ)^d * error d = 1 := by
        rw [error, ← mul_pow]; norm_num
      rw [add_mul,mul_assoc (2*_),key]
      linarith
    exact ⟨⟨⌊scaleEntry g i j⌋.toNat,by omega⟩,(Int.toNat_of_nonneg low).symm⟩
  choose p h using ex
  exact Set.mem_iUnion.mpr ⟨p,hg,h⟩

private theorem close {p : Idx n} {x y : GL n ℝ} (hx : x ∈ cell p) (hy : y ∈ cell p) :
    ‖x.val - y.val‖ ≤ d * error d := by
  have e0 := error_pos d
  apply le_of_sq_le_sq _ (by positivity)
  rw [frob_sq]
  calc
    _ ≤ ∑ _ : n, ∑ _ : n, error d ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [Matrix.sub_apply,sq_le_sq,abs_of_pos e0,abs_le]
      have a := Int.floor_eq_iff.mp (hx.2 i j)
      have b := Int.floor_eq_iff.mp (hy.2 i j)
      rw [scaleEntry, le_div_iff₀ e0, div_lt_iff₀ e0] at a b
      constructor <;> linarith
    _ = _ := by simp; ring

theorem exists_ensemble : ∃ f : Fin (length d) → GL n ℝ, Ensemble f := by
  obtain ⟨f,hf,h⟩ := Round.sample μ measurable_cell cells_disjoint cells_union μ_real_pos
    (2*error d) (by linarith [error_le (Fintype.card_pos (α := n))]) core_bound (length d)
  refine ⟨f,fun k => bounded (hf k),?_⟩
  intro a ha
  obtain ⟨σ, good, mass, wit⟩ := h _ (preserving (a := a) ha)
  refine ⟨σ, good, ?_, ?_⟩
  · have ex : (Fintype.card (Idx n) : ℝ)^2 = error d * length d := by
      simp [Idx,← pow_mul,length]
      rw [mul_left_comm,error,← mul_pow]
      norm_num
    rw [ex] at mass
    linarith
  · intro k hk
    obtain ⟨x,i,j,hx,hg,hy,hh⟩ := wit k hk
    refine ⟨(adjust (a*x))⁻¹,
      follows_of_close (bounded hx.1) (bounded hy.1) (close hg hx) (close hh hy) ?_,
      follows_of_close (bounded hy.1) (bounded hx.1) (close hh hy) (close hg hx) ?_⟩
    · simp [return_eq]
    · simp [return_eq, mul_assoc]

end OAI.NumberTheory.RankCircuits.Frames
