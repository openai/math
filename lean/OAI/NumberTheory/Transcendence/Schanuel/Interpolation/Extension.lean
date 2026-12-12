module

public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Horizontal
public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Action
public import OAI.NumberTheory.Transcendence.Schanuel.Register.RoundingLaws
import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Configuration
import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Lifting
import OAI.NumberTheory.Transcendence.Schanuel.Register.NormalProduct
import OAI.NumberTheory.Transcendence.Schanuel.Growth.Projection
import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Lifts
import OAI.NumberTheory.Transcendence.Schanuel.Growth.MatrixAction
import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductSteps
import OAI.NumberTheory.Transcendence.Schanuel.Register.BasisChange

/-!
# From Veronese disks to horizontal disks

The inclusion and projection of a graded subquotient yield interpolation constraints. Normality
gives uniqueness for these constraints and transfers interpolation to horizontal disks.
-/

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation
noncomputable section

open Matrix Filter Topology
open Growth Register FullRegister MovingFlags
open scoped Alphabet

variable {ι α β : Type} {M : DigitScale ι} {d : ℕ}

/-! ## Near-identity changes of frame -/

variable [Fintype α] [Fintype β]

section
variable [DecidableEq α]
open scoped Matrix.Norms.Frobenius

theorem closeGL (A : ι → Matrix α α ℂ) (h : ∀ᶠ i in M.U, Close (A i)) :
    M.SmallGL (matrixGerm M.U A) (matrixGerm M.U fun i => (A i)⁻¹) := by
  obtain ⟨X, x, toa⟩ := compact_close.ultrafilter_le_nhds
    (M.U.map A) (le_principal_iff.mpr h)
  change Close X at x
  change Tendsto A M.U (𝓝 X) at toa
  have sm {F : ι → Matrix α α ℂ} {Y} (t : Tendsto F M.U (𝓝 Y)) :
      M.Small (matrixGerm M.U F) := by
    intro a b
    obtain ⟨c, hc⟩ := (((continuous_apply_apply a b).tendsto Y).comp t).norm.isBoundedUnder_le
    exact M.K.log.sub_of_bounded c hc
  refine ⟨⟨?_, ?_⟩, sm toa, sm ((continuousAt_matrix_inv X ?_).tendsto.comp toa)⟩
  · rw [← matrixGerm_mul, ← matrixGerm_one]
    exact matrixGerm_congr (h.mono fun _ hi => hi.inv.right)
  · rw [← matrixGerm_mul, ← matrixGerm_one]
    exact matrixGerm_congr (h.mono fun _ hi => hi.inv.left)
  · rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det X).mp x.inv.isUnit).ne_zero

theorem nearGL {A : ι → Matrix α α ℂ} (h : Tendsto A M.U (𝓝 1)) :
    M.SmallGL (matrixGerm M.U A) (matrixGerm M.U fun i => (A i)⁻¹) := by
  refine closeGL A ((h.sub tendsto_const_nhds).norm.eventually
    (ge_mem_nhds (show ‖(1 : Matrix α α ℂ) - 1‖ < 1/2 by simp)))

end

variable [StateSpace.Facts]

/-! ## Macroscopic slots -/

structure Stack (M : DigitScale ι) (d : ℕ) where
  x : Fin d → FullRegister M Unit
  anti : Antitone x
  cap : ∀ i, LimitState.Band 0 1 (x i)
  max : ∀ i, Maxwell M (x i)
  norm : ∀ i j, LimitState.Normal (x i) (x j)

namespace Stack

variable (S : Stack M d)

def atDeg (p : α → Fin d) : FullRegister M α := lineup fun i => S.x (p i)

theorem band (p : α → Fin d) : LimitState.Band 0 1 (S.atDeg p) :=
  band_lineup.mpr ⟨zero_le_one, fun _ => S.cap _⟩

theorem arrow [DigitScale.Facts] {p : α → Fin d} {q : β → Fin d}
    {f : Matrix β α (UltraGerm M.U ℂ)} (hf : M.Small f)
    (support : ∀ i j, f i j ≠ 0 → q i ≤ p j) :
    Arrow f (S.atDeg p) (S.atDeg q) := by
  refine arrow_lineup_lineup.mpr fun i j => ?_
  by_cases z : f i j = 0
  · simp [z]
  exact (S.max _ _ (hf i j)).weaken le_rfl (S.anti (support i j z))

variable [NeZero d] (p : α → Fin d)

def slot : Slot M α := ⟨S.atDeg ⊤, S.atDeg ⊥, S.atDeg p⟩

theorem fits : (S.slot p).Fits (S.atDeg p) :=
  ⟨S.band p, lineup_mono (fun _ => S.anti le_top), lineup_mono (fun _ => S.anti bot_le), rfl⟩

theorem fits_push [DigitScale.Facts] [DecidableEq α] {f g} (fg : M.SmallGL f g) :
    (S.slot p).Fits (push f (S.atDeg p)) where
  band := band_push _ (S.band p)
  lower := (le_push fg (S.band p).lower).mpr (S.arrow fg.bwd fun _ _ _ => le_top)
  upper := (push_le (S.band ⊥).lower).mpr (S.arrow fg.fwd fun _ _ _ => bot_le)
  size := length_push fg (S.band p).lower

variable {S p}

theorem normal {a b : FullRegister M α} (ha : (S.slot p).Fits a) (hb : (S.slot p).Fits b) :
    LimitState.Normal a b :=
  have n : LimitState.Normal (S.slot p).lo (S.slot p).hi := normal_lineup.mpr fun _ => S.norm _ _
  (n.middle ha.lower ha.upper).symm.trans (n.middle hb.lower hb.upper)

-- Pairing is unambiguous within the normal interval.
theorem unique {a b : FullRegister M α} {v : M.Micro α} (ha : (S.slot p).Fits a)
    (hb : (S.slot p).Fits b) (pa : Pairs a v) (pb : Pairs b v) : a = b :=
  (normal ha hb).eq ((pa.sq_zero_iff pb).mpr (by simpa using M.negligible_zero))

/-! ## Marker bound -/

theorem marked [DigitScale.Facts] [Microstates.Ready] [Microstates.Paired] [DecidableEq α]
    {v} (hv : Pairs (S.atDeg p) v) :
    Marked v := by
  intro H h ε small
  have gl := closeGL (M := M) H (.of_forall h)
  obtain ⟨c, hc⟩ := (normal (S.fits_push p gl) (S.fits p)).toLocal.sq_finite
  let f i := dist (act H v i) (v i)
  have b : M.eval (fun i => (f i)^2) ≤ algebraMap ℝ _ c :=
    ((hv.push (S.band p) gl).sq_le_iff hv c).mp hc
  have a : algebraMap ℝ _ 0 ≤ M.eval (fun i => (f i)^2) :=
    (map_zero _).trans_le (M.eval_nonneg (.of_forall fun _ => sq_nonneg _))
  have t := (tendsto_trim_bounded a b).mul (small.pow 2)
  rw [show (0:ℝ)^2 = 0 by norm_num, mul_zero] at t
  refine M.eval_eq_zero_iff.mpr (t.congr fun i => ?_)
  dsimp only [f]
  ring

/-! ## The Clip -/

def webDeg (p : α → Fin d) (i : Web p) := i.val.2

variable [DecidableEq α]

def clip (S : Stack M d) (p : α → Fin d) : Clip M (α × Fin d) (Web p) α where
  left := S.slot Prod.snd
  middle := S.slot (webDeg p)
  right := S.slot p
  j := (joined p).map (constGerm M.U)
  p := (viewed p).map (constGerm M.U)

section
omit [NeZero d]

def Graded (p : α → Fin d) (q : β → Fin d) (J : Matrix β α ℂ) :=
  ∀ i j, J i j ≠ 0 → p j = q i

omit [StateSpace.Facts] [Fintype α] in
theorem gradedJoin : Graded (webDeg p) Prod.snd (joined p) := by
  intro i j h
  simp [joined, Matrix.one_apply] at h
  subst i
  rfl

omit [StateSpace.Facts] [Fintype α] in
theorem gradedView : Graded (webDeg p) p (viewed p) := by
  intro i j h
  simp [viewed, Matrix.one_apply] at h
  subst j
  rfl

variable {q : β → Fin d} {J : Matrix β α ℂ}
omit [DecidableEq α]

omit [StateSpace.Facts] [Fintype α] [Fintype β] in
theorem Graded.transpose (h : Graded p q J) : Graded q p Jᵀ :=
  fun i j z => (h j i z).symm

variable [DigitScale.Facts] (S)

theorem thread (h : Graded p q J) :
    Arrow (J.map (constGerm M.U)) (S.atDeg p) (S.atDeg q) :=
  S.arrow (.constGerm _) fun i j z => (h i j (fun c => z (by simp [c]))).ge

theorem weave (h : Graded p q J)
    {F : ι → Matrix α α ℂ} {G : ι → Matrix β β ℂ}
    (hf : M.Small (matrixGerm M.U F)) (hg : M.Small (matrixGerm M.U G))
    (comm : ∀ i, G i * J = J * F i) :
    Arrow (J.map (constGerm M.U))
      (push (matrixGerm M.U F) (S.atDeg p))
      (push (matrixGerm M.U G) (S.atDeg q)) := by
  have e : matrixGerm M.U G * J.map (constGerm M.U) = J.map (constGerm M.U) * matrixGerm M.U F := by
    rw [← matrixGerm_const, ← matrixGerm_mul, ← matrixGerm_mul]
    exact matrixGerm_congr (.of_forall comm)
  rw [arrow_from_push hf (.constGerm _) (push_lower ..), ← e]
  exact (arrow_push ..).mul (S.thread h) hg (.constGerm _)

end

variable [DigitScale.Facts]

theorem roundTrip {a c : FullRegister M α} {b : FullRegister M β} {J : Matrix β α ℂ} {P : Matrix α β ℂ}
    (h : Arrow (J.map (constGerm M.U)) a b) (g : Arrow (P.map (constGerm M.U)) b c)
    (inv : P * J = 1) : a ≤ c := by
  have f := g.mul h (.constGerm _) (.constGerm _)
  rwa [← Matrix.map_mul, inv, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _), arrow_one] at f

-- A configuration with standard left point also has standard right point.
-- Recover the middle by composing the joining arrow with a transpose arrow;
-- then recover the right in a similar way.
theorem config_unique {b c}
    (h : (S.clip p).Config (S.atDeg Prod.snd) b c) :
    c = S.atDeg p := by
  have eb : b = S.atDeg (webDeg p) := by
    refine LimitState.eq_of_length_le ?_ h.middle.size.ge
    refine roundTrip (J := joined p) h.join (S.thread gradedJoin.transpose) ?_
    rw [joined, transpose_submatrix, transpose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      Matrix.one_mul, submatrix_one _ Subtype.val_injective]
  subst b
  symm
  refine LimitState.eq_of_length_le ?_ h.right.size.le
  refine roundTrip (P := viewed p) (S.thread gradedView.transpose) h.view ?_
  rw [viewed, transpose_submatrix, transpose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.one_mul, submatrix_one _ (spot_inj p)]

-- Test for pad criterion. This is the interface of slot fees/matching
-- with the kinetic barrier.
theorem test [Microstates.Ready] [Microstates.Paired] [Microstates.RepDistance] {e v}
    (he : Pairs (S.atDeg (α := α × Fin d) Prod.snd) e)
    (hv : Pairs (S.atDeg p) v) :
    Test p e v (S.clip p).cost where
  penalty := (S.clip p).cost_penalty
  linked U H hu hl := by
    choose V lace using (show ∀ i, ∃ V, Laced p (U i) V (H i) from hl)
    have u := closeGL (M := M) U (.of_forall hu)
    have w := closeGL (M := M) V (.of_forall fun i => (lace i).smaller.trans (hu i))
    have t := closeGL (M := M) H (.of_forall fun i => (hl i).close (hu i))
    rw [Clip.cost_faint_iff]
    exact ⟨_, _, _,
      ⟨S.fits_push Prod.snd u, S.fits_push (webDeg p) w, S.fits_push p t,
        S.weave gradedJoin w.fwd u.fwd (fun i => (lace i).join),
        S.weave gradedView w.fwd t.fwd (fun i => (lace i).view)⟩,
      he.push (S.band _) u, hv.push (S.band _) t⟩
  recognize y h := by
    rw [Clip.cost_faint_iff] at h
    obtain ⟨a, b, c, h, ha, hc⟩ := h
    have ea := unique (S.fits Prod.snd) h.left he ha
    subst a
    rw [config_unique h] at hc
    exact (hv.sq_zero_iff hc).mp (LimitState.sq_self _)

/-! ## Seeding -/

variable [Microstates.RepDistance]

omit [DecidableEq α] [NeZero d] [DigitScale.Facts] in
theorem pairs_copies {x : M.Micro (Fin d)} (hx : Pairs (lineup S.x) x) :
    Pairs (S.atDeg Prod.snd) (copies α x) := by
  have h : Pairs (lineup (fun i : Σ _ : α, Fin d => S.x i.2))
      (fun t => (M.microstates t).tensorFamily (fun _ => x t)) := by
    rw [lineup_sigma]
    exact Pairs.deck (fun _ => hx)
  have r := h.reindex (Equiv.sigmaEquivProd ..)
  rw [reindex_lineup] at r
  exact r

variable [Microstates.Ready] [Microstates.GLAction] [Microstates.Paired]

omit [NeZero d] [DigitScale.Facts] in
theorem seeds (hl : ∀ i, Liftable (S.x i)) (hd : VeroneseDisk S.x) :
    ∃ x, Pairs (lineup S.x) x ∧ Seeds x := by
  obtain ⟨x, hx, max⟩ := Liftable.lineup hl
  refine ⟨x, hx, max, fun r pos small => ?_⟩
  obtain ⟨u, hu, h⟩ := exists_pairs_disc (hd r pos small)
  let V (i) (z : ClosedUnitDisc) := vine d (r i * (z:ℂ))
  let f (i) (z : ClosedUnitDisc) := dist ((M.microstates i).gl (V i z) (x i)) (u i z)
  have hf (z : ι → ClosedUnitDisc) : M.Negligible fun i => f i (z i) := by
    have tn : Tendsto (fun i => V i (z i)) M.U (𝓝 1) := by
      rw [← vine_zero d]
      refine ((vine_continuous d).tendsto 0).comp (squeeze_zero_norm (fun i => ?_) small)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pos i).le]
      exact mul_le_of_le_one_right (pos i).le (by rw [← dist_zero_right]; exact (z i).property)
    exact ((hx.push (S.band id) (nearGL tn)).sq_zero_iff (h z)).mp (LimitState.sq_self _)
  have : Nonempty ClosedUnitDisc := ⟨0, by simp⟩
  obtain ⟨η, hη, bd⟩ := Scale.negligible_uniform (.of_forall M.weight_pos) f hf
  exact ⟨η, hη, bd.mono fun i hi => ⟨u i, hu i, fun z hz =>
    (le_abs_self (f i ⟨z, hz⟩)).trans (hi _)⟩⟩

/-! ## From pad interpolation to macro interpolation -/

omit [DigitScale.Facts] [Microstates.Ready] [Microstates.GLAction] [Microstates.Paired] [DecidableEq α] in
theorem disc {x : (ι → ClosedUnitDisc) → FullRegister M α} (hx : HasContinuousRep x)
    (fit : ∀ z, (S.slot p).Fits (x z)) {u : ∀ i, ℂ → (M.microstates i).Pad α}
    (hu : ∀ i, CAT.WHolo (u i) (Metric.closedBall 0 1))
    (pair : ∀ z, Pairs (x z) (fun i => u i (z i))) : Disc x := by
  obtain ⟨y, hy, eq⟩ := hx.on_rim.extend
  refine hy.congr fun z => ?_
  have hr ζ : (S.slot p).Fits (y (rim ζ)) := by rw [eq]; exact fit _
  have fy : (S.slot p).Fits (y z) :=
    ⟨hy.band z,
      (Disc.const (S.band ⊤)).le_of_rim hy (fun ζ => (hr ζ).lower) z,
      hy.le_of_rim (.const (S.band ⊥)) (fun ζ => (hr ζ).upper) z,
      hy.length_of_rim (fun ζ => (hr ζ).size) z⟩
  exact unique fy (fit z) (pairs_disc hy hu (fun ζ => by rw [eq]; exact pair _) z) (pair z)

-- HorizontalExtension on a ShrinkingDisk disk. The pad argument EMERGE gives a WHolo family
-- pairing all values; DISC above fills on macro side (boundary hasContinuousRep)
-- and uses uniqueness via slots.
theorem flow (hl : ∀ i, Liftable (S.x i)) (hd : VeroneseDisk S.x)
    {g} (hg : ShrinkingDisk M.U (weight p) g) :
    Disc (fun z => push (matrixGerm M.U fun i => g i (z i)) (S.atDeg p)) := by
  obtain ⟨x, hx, hseed⟩ := seeds hl hd
  obtain ⟨v, hv⟩ := exists_pairs (S.band p)
  obtain ⟨u, hu, near⟩ := emerge hseed (marked hv) (test (pairs_copies hx) hv) hg
  have gl z := nearGL (hg.tendsto z)
  have cont : ∀ᶠ i in M.U, Continuous (fun z : ClosedUnitDisc => g i z) :=
    hg.horiz.mono fun _ h => h.continuousOn.domRestrict
  exact disc ((HasContinuousRep.const (S.band p)).push_vary (g := fun i (z : ClosedUnitDisc) => g i z) cont)
    (fun z => S.fits_push p (gl z)) hu
    (fun z => (hv.push (S.band p) (gl z)).of_negligible (near z))

end Stack
end

open FullRegister

public theorem HorizontalExtension.of_estimates [DigitScale.Facts] [Microstates.RepDistance] [Microstates.GLAction] [Microstates.Paired] :
    HorizontalExtension := by
  intro _ _ ι M d x hd ha ht hm hl hn hs
  let : NeZero d := ⟨hd⟩
  let S : Stack M d := ⟨x, ha, fun i => (ht i).band, hm, hn⟩
  intro α _ _ p g hg
  exact S.flow (p := p) hl hs hg

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
