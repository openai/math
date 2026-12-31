module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Roller
import OAI.NumberTheory.Langlands.Grading.Copies
import OAI.NumberTheory.Langlands.Split.SplitLength
import OAI.NumberTheory.Langlands.Book.Book

/-!
# Evaluation and grading of sheets

Approximate estimates of `EvalAPI` give our asymptotic rules. For
the sheet average and its normalization, we also account for small
variations of total length due to layout defect. All errors here
vanish before snapping pairings.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open _root_.Filter Topology Panel

private theorem sn_eq_of {x y z : ℕ → ℝ}
    (hz : Tendsto z atTop (𝓝 0)) (h : ∀ j, |x j - y j| ≤ z j) :
    sn x = sn y := by
  rw [← sub_eq_zero, ← map_sub]
  apply sn_zero_of_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hz.neg) hz
    (fun j => (abs_le.mp (h j)).1) (fun j => (abs_le.mp (h j)).2)

private theorem near_of {T : Tube} {x y : Pt T} {z : ℕ → ℝ}
    (hz : Tendsto z atTop (𝓝 0)) (h : ∀ j, dist (x.run j) (y.run j) ≤ z j) :
    Near x y := by
  apply (sn_eq_zero _).mp
  rw [← map_zero sn]
  apply sn_eq_of hz
  simpa [abs_of_nonneg dist_nonneg]

attribute [local instance] ScoreReady.cat

namespace Roller.Rig
variable {P : Pad} {R : Roller P} {X Y : R.SceneRoot}
variable {I J : Tags} (L : R.Rig X I)

def volume (j) := R.ℓ j (L.val j).obj
def block (j) (i) := ((L.val j).split.block i).obj

lemma volume_close (j) : |L.volume j - 1| ≤ R.η j := by
  rw [← X.size j]
  exact ((L.val j).pack.variation_le_defect _).trans ((L.cost j).trans (R.fee_le_η j))

lemma volume_pos (j) : 0 < L.volume j := by
  have := abs_lt.mp ((L.volume_close j).trans_lt (R.η_lt j))
  linarith

lemma sum_block (j) [Fintype (I j)] :
    ∑ i, R.ℓ j (L.block j i) = L.volume j :=
  ((L.val j).split.len_eq _).symm

def average [ScoreReady] :
    ((j : ℕ) → I j → Model P.paper j → ℝ) →+ H :=
  letI := L.fintype
  { toFun := fun f => sn fun j =>
      (∑ i, f j i (R.model j (L.block j i))) / L.volume j
    map_zero' := by simp only [Pi.zero_apply, Finset.sum_const_zero, zero_div]; exact map_zero sn
    map_add' := fun f g => by
      simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]
      rw [← map_add]
      rfl }

section Pairs

variable (j : ℕ)

def pairingSum [Fintype (I j)] (x y : I j → BookPoint (P.paper.Ω j)) : ℝ :=
  ∑ i, let b := (R.pan j).book (L.block j i)
       pairing (b (x i)) (b (y i))

variable [ScoreReady] [BookAPI]

omit [ScoreReady] in
private lemma dist_eq (S : (R.box j).C) (z : BookPoint (P.paper.Ω j)) :
    dist ((R.pan j).book S z) 0 = Real.sqrt (R.ℓ j S) * (R.pan j).amp z := by
  rw [← Real.sqrt_sq dist_nonneg, Book.dist_zero_sq, book_rate, mul_assoc,
    Real.sqrt_mul ((R.ℓ j).nonneg S)]
  rfl

variable {A B : ℝ} {x y : I j → BookPoint (P.paper.Ω j)}

private lemma abs_pairingSum [Fintype (I j)]
    (hx : (R.pan j).Calm x A) (hy : (R.pan j).Calm y B) :
    |L.pairingSum j x y / L.volume j| ≤ A * B := by
  rw [abs_div, abs_of_pos (L.volume_pos j), div_le_iff₀ (L.volume_pos j),
    mul_comm _ (L.volume j), ← L.sum_block j, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  apply (abs_pairing_le ..).trans
  rw [dist_eq, dist_eq, mul_mul_mul_comm, ← sq, Real.sq_sqrt ((R.ℓ j).nonneg _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hx.2 i) (hy.2 i)
    (amp_nonneg ..) hx.1) ((R.ℓ j).nonneg _)

variable [EvalAPI]

private lemma norm_error [Fintype (I j)]
    (hx : (R.pan j).Calm x A) (hy : (R.pan j).Calm y B) :
    |pairing ((R.pan j).eval (L.val j) x) ((R.pan j).eval (L.val j) y) -
      L.pairingSum j x y / L.volume j| ≤ (evalConst + 1) * R.η j * A * B := by
  rw [add_mul, add_mul, add_mul, one_mul]
  refine (abs_sub_le _ (L.pairingSum j x y) _).trans
    (add_le_add ((R.pan j).evalSpec.pair_error (L.fine j) hx hy) ?_)
  have eq : ∀ v, v - v / L.volume j = (L.volume j - 1) * (v / L.volume j) := by
    intro
    have := L.volume_pos j
    field_simp
  rw [eq, abs_mul, mul_assoc (R.η j)]
  exact mul_le_mul (L.volume_close j) (L.abs_pairingSum j hx hy)
    (abs_nonneg _) (R.η_pos j).le

private lemma dist_bound (hx : (R.pan j).Calm x A) :
    dist ((R.pan j).eval (L.val j) x) 0 ≤ Real.sqrt (evalConst + 2) * A := by
  let := L.fintype j
  have ec := evalConst_pos
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hx.1)
  rw [← pairing_self, mul_pow, Real.sq_sqrt (by positivity)]
  have h := (L.norm_error j hx hx)
  have k := L.abs_pairingSum j hx hx
  linear_combination (abs_le.mp h).2 + (abs_le.mp k).2 +
    (evalConst + 1) * A ^ 2 * (R.η_lt j).le

end Pairs

variable [ScoreReady] [BookAPI] [EvalAPI]

def sheet : Sheet (R.tube X) P.paper I where
  ev := L.ev
  avg := L.average
  mono := by
    let := L.fintype
    exact fun _ _ h => sn_mono fun j => div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => h j i _) (L.volume_pos j).le
  rate b := by
    let := L.fintype
    apply congrArg sn
    funext j
    change (∑ i, ((R.pan j).book (L.block j i)).rate * b j) / L.volume j =
      P.paper.rate j * b j
    simp only [book_rate, R.rate j, ← Finset.sum_mul]
    rw [sum_block, mul_assoc, mul_div_cancel_left₀ _ (L.volume_pos j).ne']
  pair hx hy := by
    let := L.fintype
    obtain ⟨a, ha⟩ := R.calm hx
    obtain ⟨b, hb⟩ := R.calm hy
    exact sn_eq_of (R.vanish₂ a b (evalConst + 1)) (fun j => L.norm_error j (ha j) (hb j))

theorem finer {N : R.Rig X J} {f} (h : L.Arrow N f) :
    L.sheet.Finer N.sheet f := by
  let := L.finite
  let := N.finite
  have err {x : Ink P.paper J} {a : ℝ} (ha : ∀ j, (R.pan j).Calm (x j) (R.rising a j)) (j) :
      dist ((N.sheet.ev x).run j) ((L.sheet.ev (along f x)).run j) ≤
        evalConst * R.η j * R.rising a j := by
    rw [dist_comm]
    exact (R.pan j).evalSpec.refines (L.fine j) (N.fine j)
      ((h j).mono (R.fee_le j)) (ha j)

  constructor
  · intro x hx
    obtain ⟨a, ha⟩ := R.calm hx
    exact near_of (R.vanish a _) (err ha)
  · intro x y hx hy
    obtain ⟨a, ha⟩ := R.calm hx
    obtain ⟨b, hb⟩ := R.calm hy
    apply sn_eq_of (R.vanish₂ a b (evalConst * Real.sqrt (evalConst + 2)))
    intro j
    refine (abs_pairing_sub_le ..).trans ((mul_le_mul (err ha j)
      (L.dist_bound j (hb j)) dist_nonneg (dist_nonneg.trans (err ha j))).trans ?_)
    exact le_of_eq (by ring)

theorem copies [CopyAPI] {m} {N : R.Rig Y I} (h : L.Tracks m N) :
    L.sheet.Copies (R.beam m) N.sheet := by
  let := L.finite
  intro x hx
  obtain ⟨a, ha⟩ := R.calm hx
  apply near_of (R.vanish a evalConst)
  intro j
  exact CopyAPI.error (R.pan j) (m j).gr (L.fine j) (N.fine j)
    ((h j).mono (R.fee_le j)) (ha j)
    ((R.step m j).ge ((R.pan j).eval (L.val j) (x j)))

end Roller.Rig

variable [ScoreReady] [BookAPI] [EvalAPI]

namespace Roller
variable {P : Pad} (R : Roller P)

def atlas (X) : Atlas (R.tube X) P.paper where
  Shape := R.Rig X
  center := R.root X
  sheet L := L.sheet
  Arrow := Rig.Arrow
  arrow_center := Rig.arrow_root
  finer h := Rig.finer _ h

theorem copies_root [CopyAPI] {X Y} (m : R.motion X Y) :
    (R.atlas X).root.Copies (R.beam m) (R.atlas Y).root := by
  refine (R.root X).copies (N := R.root Y) (m := m) ?_
  intro j
  have h : (m j).gr.Blockwise (Split.single _ ()) (Split.single _ ()) :=
    fun _ => RelA.blockwise_single _ _
  exact h.copies.mono (R.fee_nn j)

end Roller

/-- The remaining band-transition input, to be proved using
staircase estimates. -/
def RollFraming : Prop :=
  ∀ {P : Pad} (R : Roller P) (X), Framed (R.atlas X)


end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
