module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.Spectators
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.PairCalculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.DiskEnergy
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.PairMeasurements

/-!
# Quiet directions and local quotes

* A unitary respecting classes of equal nodes fixes the state.
  As in OAI.NumberTheory.Transcendence.IteratedPeriods.Tall.MaxwellSplit `graded_unitary_fixed`,
  now for this paper's pad (`cfamily`/wire); here by peeling one class at a time.
* Exponentials of quiet matrices give examples.
* To bound local Lipschitz rate we can freely subtract any
  quiet perturbation to the left derivative.
* Finish the local formula estimates and disk budget.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open SurfaceEnergy Filter SurfaceMetric NormedSpace
open scoped Topology Matrix.Norms.Frobenius ComplexConjugate Cabin

variable [Digit] {A : Arena} {t : Therm}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "N" => ComplexState A t Unit
local notation "F" => Matrix ι ι ℂ

section Unitary

open Matrix
variable [StateLaws] [A.FlagInterpolation] [A.Fold]

lemma graded_wire (f : ι → N) (hf : ∀ i, (f i).Maxwell)
    {g : F} (u : star g * g = 1) (h : ∀ i j, g i j ≠ 0 → f i = f j) :
    (StateSpace.cfamily f).wire g = StateSpace.cfamily f := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl => rw [Subsingleton.elim g 1, StateSpace.wire_one]
    | inr hi =>
      obtain ⟨k⟩ := hi
      let p := fun i => f i = f k
      let L := {i // p i}
      let R := {i // ¬p i}
      let e : L ⊕ R ≃ ι := Equiv.sumCompl p
      let b := g.submatrix (Subtype.val : L → ι) (Subtype.val : L → ι)
      let c := g.submatrix (Subtype.val : R → ι) (Subtype.val : R → ι)
      have split : reindex e.symm e.symm g = fromBlocks b 0 0 c := by
        ext (i|i) (j|j) : 2
        · rfl
        · exact not_not.mp fun hz => j.2 ((h i j hz).symm.trans i.2)
        · exact not_not.mp fun hz => i.2 ((h i j hz).trans j.2)
        · rfl
      have s : star (reindex e.symm e.symm g) * reindex e.symm e.symm g = 1 :=
        let v := reindexRingEquiv ℂ e.symm
        (v.map_mul _ _).symm.trans ((congrArg v u).trans v.map_one)
      rw [split, Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose,
        fromBlocks_multiply] at s
      rw [← fromBlocks_one] at s
      simp only [conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at s
      have ub : star b * b = 1 := congrArg toBlocks₁₁ s
      have uc : star c * c = 1 := congrArg toBlocks₂₂ s
      have lt : Fintype.card R < n := by
        rw [← hn]; exact Fintype.card_subtype_lt (x := k) (not_not.mpr rfl)
      apply (StateSpace.isometry_creindex e.symm).injective
      rw [← StateSpace.wire_creindex (vet_unitary u), split, StateSpace.creindex_cfamily, StateSpace.cfamily_sum,
          StateSpace.wire_ctensor (vet_unitary ub) (vet_unitary uc)]
      refine congrArg₂ StateSpace.ctensor ?_ (ih _ lt _ (fun _ => hf _) uc (fun i j => h i j) rfl)
      rw [show (fun i => f (e.symm.symm (.inl i))) = (fun _ => f k)
        from funext fun i => i.2]
      exact constant_wire (hf k) ub

lemma Quiet.fix {f : ι → N} {K : F} (h : Quiet f K) (hf : ∀ i, (f i).Maxwell)
    (s : ℝ) :
    (StateSpace.cfamily f).wire (exp (s • K)) = StateSpace.cfamily f := by
  classical
  refine graded_wire f hf (exp_unitary h.1 s) fun i j nz => ?_
  -- Grade projector trick; cf OAI.NumberTheory.Transcendence.MumfordTate.L.Split commute_diagonal_iff
  -- (there on an unvarying-block-size index).
  let d (x : N) : ℂ := if x = f i then 1 else 0
  have c : Commute (diagonal (d ∘ f)) K := by
    rw [commute_iff_eq]; ext m n : 2
    simp only [diagonal_mul, mul_diagonal, Function.comp_apply]
    by_cases e : K m n = 0
    · simp [e]
    · rw [h.2 _ _ e, mul_comm]
  have e := congrArg (fun M => M i j) (c.smul_right s).exp_right.eq
  by_contra bad
  simp [d, Ne.symm bad, nz] at e

lemma Quiet.thrust {f : ι → N} {K : F} (h : Quiet f K) (hf : ∀ i, (f i).Maxwell) :
    OrbitDisplacementBound (StateSpace.cfamily f) K 0 := by intro s; simp [sway,h.fix hf s]

end Unitary

section Rate
open scoped NNReal
variable [StateLaws] [A.FlagInterpolation] [A.Fold]
variable {B : ℝ} {z : ℂ} {g : ℂ → Matrix ι ι ℂ} {y : ℂ → ComplexState A t ι}

/-- Adapted from SurfaceMetric.Pitch pitch_of_strict, with fderivative. -/
lemma rate_of_left {x : ComplexState A t ι} (ho : OrbitBound x B)
    (hd : (g z).det ≠ 0)
    {T : ℂ →L[ℝ] F} (hg : HasStrictFDerivAt (fun w => (g z)⁻¹ * g w) T z)
    (hy : ∀ᶠ w in 𝓝 z, y w = x.wire (g w))
    {L : ℝ} (hL : ∀ v, ‖T v‖ ≤ L * ‖v‖) :
    Pitch y z (B * L) := by
  refine (pitch_relative ho hd ?_).of_eq (EventuallyEq.symm hy)
  have n : 0 ≤ L := by simpa using (norm_nonneg _).trans (hL 1)
  intro C hC
  obtain ⟨d,p,q⟩ := exists_between hC
  obtain ⟨s,a,b⟩ := hg.exists_lipschitzOnWith_of_nnnorm_lt
    (K := (⟨d,n.trans p.le⟩ : ℝ≥0)) ((T.opNorm_le_bound n hL).trans_lt p)
  exact pitch_of_lipschitzOnWith b a C q

lemma rate_of_loud {f : ι → N} (hf : ∀ i, (f i).Maxwell) (ho : OrbitBound (StateSpace.cfamily f) B)
    (hd : (g z).det ≠ 0) (hg : ContDiffAt ℝ 1 g z)
    (hy : ∀ᶠ w in 𝓝 z, y w = (StateSpace.cfamily f).wire (g w))
    {T : ℂ →L[ℝ] F} (quiet : ∀ v, Quiet f (left g z v - T v))
    {L : ℝ} (hL : ∀ v, ‖T v‖ ≤ L * ‖v‖) :
    Pitch y z (B * L) := by
  let K := left g z - T
  let u (w : ℂ) := exp ((-K) (w - z))
  have uz : u z = 1 := by simp [u]
  have du : HasStrictFDerivAt u (-K) z := by
    have h : HasStrictFDerivAt (fun w => (-K) w - (-K) z) (-K) z :=
      (-K).hasStrictFDerivAt.sub_const _
    simp_rw [← map_sub] at h
    exact (show HasStrictFDerivAt exp (1 : F →L[ℝ] F) ((-K) (z-z))
      from by rw [sub_self, map_zero]; exact hasStrictFDerivAt_exp_zero).comp z h
  let j (w : ℂ) := g w * u w
  have jz : j z = g z := by simp [j,uz]
  refine rate_of_left (g := j) ho (by rwa [jz]) ?_ ?_ hL
  · rw [jz]
    simp only [j, ← mul_assoc]
    have h := (left_deriv hg).mul' du
    erw [uz, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), MulOpposite.op_one,
      one_smul, one_smul] at h
    rw [← show -K + left g z = T by dsimp [K]; abel]
    exact h
  · filter_upwards [hy, hg.continuousAt.eventually (vet_thick hd)] with w hw hw'
    have fix := Quiet.fix (K := K (w-z)) (quiet _) hf (-1)
    rw [neg_one_smul] at fix
    unfold j u
    rw [hw, StateSpace.wire_mul hw' (vet_exp _), neg_apply, fix]

end Rate

/-! ## From pair to whole frame -/

section Algebra
omit [Digit]

lemma tag_nonneg (α : Type) [Fintype α] : 0 ≤ tag α := by unfold tag; positivity

namespace Dial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Dial E)

lemma bill_zero : D.bill 0 0 = 0 := by simp [bill]

lemma bill_sum {α : Type*} (s : Finset α) (x y : α → E) (a : α → ℝ)
    (h : ∀ i, D.bill (x i) (y i) ≤ a i) (b : ℝ) (hb : s.card ≤ b) :
    D.bill (∑ i ∈ s, x i) (∑ i ∈ s, y i) ≤ b * ∑ i ∈ s, a i := by
  classical
  have t (u : Finset α) :
      √(D.bill (∑ i ∈ u, x i) (∑ i ∈ u, y i)) ≤ ∑ i ∈ u, √(D.bill (x i) (y i)) := by
    induction u using Finset.induction with
    | empty => simp [bill_zero]
    | @insert i u h ih =>
      simp only [Finset.sum_insert h]
      exact (D.triangle ..).trans (by gcongr)
  rw [← Real.sq_sqrt (D.bill_nonneg ..)]
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) (t s) 2).trans ?_
  have n (i) (_ : i ∈ s) := (D.bill_nonneg ..).trans (h i)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show ∑ _i ∈ s, (1 : ℝ) ≤ b from by simpa using hb) (Finset.sum_nonneg n))
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ => zero_le_one) n
    (fun i _ => by rw [Real.sq_sqrt (D.bill_nonneg ..),one_mul]; exact h i)

omit [DecidableEq ι] in
lemma tag_sum (x y : ι → ι → E) (a : ι → ι → ℝ)
    (h : ∀ i j, D.bill (x i j) (y i j) ≤ a i j) :
    D.bill (∑ i, ∑ j, x i j) (∑ i, ∑ j, y i j) ≤ tag ι * (∑ i, ∑ j, a i j) := by
  simpa [Fintype.sum_prod_type] using D.bill_sum Finset.univ
    (fun p : ι × ι => x p.1 p.2) (fun p => y p.1 p.2) (fun p => a p.1 p.2)
    (fun _ => h ..) _ (by simp [tag,sq])

end Dial

open Matrix

omit [Fintype ι] in
lemma spark_zero (i j : ι) : spark i j 0 = 0 := by simp [spark]

lemma spark_sum (d : F) (v : ℂ) :
    v • d + star (v • d) = ∑ i, ∑ j, spark i j (d i j * v) := by
  conv_lhs => rw [matrix_eq_sum_single (v • d)]
  simp [spark, Finset.sum_add_distrib, Matrix.star_eq_conjTranspose, mul_comm]

lemma spark_phase (a : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ ζ : ℂ,
      spark false true (a * ζ) =
        let g := Matrix.diagonal (fun i : Bool => if i then 1 else u)
        ‖a‖ • (g * l 1 1 ζ * star g) := by
  refine ⟨Complex.exp ((a.arg:ℂ)*Complex.I), by simp, fun ζ => ?_⟩
  dsimp only
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I a]
  rw [← spark_pair]
  ext (_|_) (_|_) : 2 <;>
    simp [Matrix.star_eq_conjTranspose, l, -Complex.norm_mul_exp_arg_mul_I,
      mul_assoc, mul_comm, mul_left_comm, Complex.real_smul]

end Algebra

variable [Cabin] [MeshCosts.DilationBounds.{1,1}] [MeshCosts.Scale.{1,1}] [MeshCosts.CuspComparison.{1}]
variable [A.FlagInterpolation] [A.Fold] [A.Spry]

lemma partials {P : PairGauge} (p : Matches P)
    {f : ι → N} (hf : ∀ i, (f i).Maxwell) (ho : OrbitLip (StateSpace.cfamily f))
    {B} (hB : Appraisal B) {D} (M : OrbitDensityFormula general glCoord (StateSpace.cfamily f) B D) :
    Partials P f D := by
  have entry {i j} := OrbitDensityFormula.single p hf ho hB M (i := i) (j := j)
  have H : Formula general glCoord (StateSpace.cfamily f) B D := by
    obtain ⟨_,k⟩ := formulas.gl ho hB
    exact (M.eq_gl k.bill).symm ▸ k
  have zero {k} (hk : Quiet f k) : D.p k k = 0 :=
    le_antisymm ((H.square_cap (hk.thrust hf)).trans (by simp)) (D.nonneg k)
  have q {k l} (hk : Quiet f k) (hl : Quiet f l) (u v) :
      D.bill (k+u) (l+v) = D.bill u v :=
    D.bill_congr (by simpa using zero hk) (by simpa using zero hl)
  refine ⟨zero,q,D.triangle,
    fun h a => (entry h a).1, fun h a => (entry h a).2,
    fun u v => ⟨?_,?_⟩⟩
  · intro d k l eu ev hd hk hl r hr
    have s := spark_sum d 1
    simp only [one_smul,mul_one] at s
    rw [eu,ev,q hk hl,s,spark_sum,frob_sq]
    apply le_trans (D.tag_sum _ _ (fun i j => r * ‖d i j‖^2) ?_) (by simp [Finset.mul_sum])
    intro i j
    by_cases z : d i j = 0
    · simp [z,spark_zero,D.bill_zero]
    · have n : i ≠ j := by rintro rfl; exact z (hd i)
      rw [(entry n _).1,mul_comm]
      exact mul_le_mul_of_nonneg_right (hr i j z) (sq_nonneg _)
  · intro d k l eu ev hd hk hl r hr b hb
    rw [Matrix.matrix_eq_sum_single u, Matrix.matrix_eq_sum_single v,
      frob_sq d, frob_sq k, frob_sq l]
    refine le_trans (D.tag_sum _ _ (fun i j =>
      r * ‖d i j‖^2 + b^2 * (‖k i j‖^2 + ‖l i j‖^2)) ?_)
      (by simp [mul_add,Finset.sum_add_distrib,Finset.mul_sum])
    intro i j
    rw [eu, ev, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    obtain rfl|n := eq_or_ne i j
    · simp only [hd, norm_zero, mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact (D.bill_le ..).trans <| (add_le_add
        (H.square_cap (thrust_diag (hf i) (hb i) _))
        (H.square_cap (thrust_diag (hf i) (hb i) _))).trans (by simp [mul_pow,mul_add])
    · rw [hk _ _ n,hl _ _ n,add_zero,add_zero,mul_comm Complex.I,(entry n _).2,mul_comm]
      by_cases z : d i j = 0
      · simp [z]
      · simpa using mul_le_mul_of_nonneg_right (hr i j z) (sq_nonneg ‖d i j‖)

open MeasureTheory Metric

lemma quotes {P : PairGauge} (p : Matches P)
    (f : ι → N) (hf : ∀ i, (f i).Maxwell) (ho : OrbitLip (StateSpace.cfamily f))
    {B} (hB : Appraisal B)
    {s : Set ℂ} (hs : IsOpen s) {g : ℂ → F} (hg : ContDiffOn ℝ 1 g s)
    (hd : ∀ z ∈ s, (g z).det ≠ 0)
    {y : ℂ → ComplexState A t ι} (hy : ∀ z ∈ s, y z = (StateSpace.cfamily f).wire (g z)) :
    LocallyLipschitzOn s y ∧
    ∀ᵐ z ∂volume.restrict s,
      FrameCostBounds P f (left g z 1) (left g z Complex.I) (B.cost y z) := by
  obtain ⟨D,M⟩ := Play.orbit hB ho
  have b : OrbitDensityFormula general glCoord (StateSpace.cfamily f) B D := by
    intro t ht G hG Gt
    filter_upwards [(M.density ht (hG.of_le (by simp))
      (fun _ h => Gt h) (fun _ _ => rfl)).2] with z hz
    exact hz.cost
  obtain ⟨a,d⟩ := M.density hs hg hd hy
  refine ⟨a, d.mono fun z hz => ?_⟩
  rw [hz.cost]
  exact (partials p hf ho hB b).quotes ..

section
omit [A.Spry] [MeshCosts.DilationBounds] [MeshCosts.Scale] [MeshCosts.CuspComparison]
variable {P : PairGauge} {f : ι → ComplexState A t Unit} {L r : ℝ}

lemma Flex.pitch (hf : ∀ i, (f i).Maxwell) {b} (ho : OrbitBound (StateSpace.cfamily f) b)
    {g : ℂ → F} {y : ℂ → ComplexState A t ι} {z}
    (h : Flex P f L r (left g z)) (hd : (g z).det ≠ 0) (hg : ContDiffAt ℝ 1 g z)
    (hy : ∀ᶠ w in 𝓝 z, y w = (StateSpace.cfamily f).wire (g w)) :
    Pitch y z (b * (2 * L)) := by
  obtain ⟨d, _, n, _, hd'⟩ := h
  let T : ℂ →L[ℝ] F := LinearMap.toContinuousLinearMap {
    toFun v := v • d + star (v • d)
    map_add' := by simp [add_smul,add_add_add_comm]
    map_smul' := by simp [mul_smul] }
  refine rate_of_loud hf ho hd hg hy (T := T) (fun v => ?_) (fun v => ?_)
  · obtain ⟨k,hk,e⟩ := hd' v
    rw [show left g z v = k + T v from e,add_sub_cancel_right]
    exact hk
  · refine (norm_add_le (v • d) (star (v • d))).trans ?_
    rw [norm_star, norm_smul, ← _root_.two_mul, mul_comm ‖v‖, ← mul_assoc]
    gcongr

omit [Cabin] [A.FlagInterpolation] [A.Fold] in
lemma Flex.cap {T} (h : Flex P f L r T) {v}
    (q : FrameCostBounds P f (T 1) (T Complex.I) v)
    (hr : 0 ≤ r) :
    v ≤ tag ι * (r * L^2) := by
  obtain ⟨d,z,n,c,t⟩ := h
  obtain ⟨k,hk,ek⟩ := t 1
  obtain ⟨l,hl,el⟩ := t Complex.I
  refine (q.both d k l (by simpa using ek) el z hk hl r c).trans ?_
  have := tag_nonneg ι
  gcongr

end

lemma density [DiskEnergyBounds.{1}] : DensityAt (A := A) (t := t) (ι := ι) where
  spark_phase := spark_phase
  spark_entries h a := by simp [spark,h,h.symm]
  spark_sum := spark_sum
  partials p _ hf ho _ hB _ M := partials p hf ho hB M
  quotes p f hf ho _ hB := fun hs _ hg hd _ hy => quotes p f hf ho hB hs hg hd hy
  rate ho _ _ hg hd _ hy _ hL := rate_of_left ho hd (left_deriv hg) hy hL
  disk p f hf b ho B hB g hg hd L r hr h := by
    intro x J c
    let s := ball (0 : ℂ) 1
    have inc : s ⊆ closedBall 0 1 := ball_subset_closedBall
    have orbit : OrbitLip (StateSpace.cfamily f) := ⟨_,ho⟩
    have lip : LipschitzOnWith c x (closedBall 0 1) := by
      have cont : ContinuousOn x (closedBall 0 1) :=
        (orbit_local.mp orbit).continuousOn.comp hg.continuousOn (fun _ => hd _)
      rw [← closure_ball (0 : ℂ) one_ne_zero] at cont ⊢
      apply LipschitzOnWith.closure cont
      refine LipschitzOnWith.of_dist_le_mul (fun _ ha _ hb =>
        (dist_le_of_pitch (convex_ball (0 : ℂ) 1) (f := x)
          (fun z hz => (h z hz).pitch hf ho (hd z (inc hz))
            ((hg.mono inc).contDiffAt (isOpen_ball.mem_nhds hz))
            (.of_forall fun _ => rfl)) ha hb).trans ?_)
      exact mul_le_mul_of_nonneg_right (by rw [← mul_assoc,mul_comm b]; exact le_max_left _ _)
        dist_nonneg
    obtain ⟨loc,v⟩ := quotes p f hf orbit hB isOpen_ball (hg.mono inc)
      (fun _ hz => hd _ (inc hz)) (y := x) (fun _ _ => rfl)
    refine ⟨lip, ?_, fun d nd => ⟨?_,?_⟩⟩
    · have ll : LocallyLipschitzOn (closedBall 0 1) x := fun _ _ =>
        ⟨_,_,self_mem_nhdsWithin,lip⟩
      have ig := (DiskEnergyBounds.cost hB.valid.toLocal ll 1).1
      apply le_trans (b := ∫ _z in s, tag ι * (r * L^2))
      · refine integral_mono_ae ig (integrableOn_const (hs := measure_ball_lt_top.ne)) ?_
        filter_upwards [v, ae_restrict_mem measurableSet_ball] with z q hz
        exact (h z hz).cap q hr
      · simp [s,Measure.real,Complex.volume_ball]
        exact le_of_eq (by ring)
    · intro a ha b hb
      simpa [(StateSpace.isometry_wire nd).edist_eq] using lip ha hb
    · exact integral_congr_ae
        (MeshCosts.cost_post (StateSpace.isometry_wire nd) (hB.action nd) isOpen_ball loc)

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open SurfaceEnergy

theorem Density.of_prerequisites [Cabin] [MeshCosts.DilationBounds.{1,1}] [MeshCosts.Scale.{1,1}]
    [MeshCosts.CuspComparison.{1}] [DiskEnergyBounds.{1}] : Density where
  atA := density

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
