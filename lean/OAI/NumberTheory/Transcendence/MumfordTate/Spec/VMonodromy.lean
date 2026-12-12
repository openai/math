module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDisc
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart
import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp
import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix
import OAI.NumberTheory.Transcendence.Shared.SpecCycle

/-!
# Monodromy

We prove the quasi-unipotence needed in our local theorem, and small-step
control of nilpotent shifts. Then give the assembly step for the local theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
namespace Pairing

open Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Operator

variable {r n : Type} [DecidableEq r] [Fintype r] [DecidableEq n] [Fintype n]
  {B : Pairing n} {F : Filtration n} {f : (r → ℂ) → Filtration n} {T N : r → Mat n}
  {z : r → ℂ} {g : Mat n}

omit [Fintype r] in
lemma high_add_nat (hz : High 0 z) (i : r) (k : ℕ) : High 0 (z + Pi.single i k) := by
  intro j
  by_cases h : j = i
  · simpa [h] using hz i
  · simpa [h] using hz j

namespace Tube

variable (t : B.Tube T f)
include t

lemma step_nat (hz : High 0 z) (i : r) (k : ℕ) :
    f (z + Pi.single i k) = push (T i ^ k) (f z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Pi.single_add, ← add_assoc, t.step _ (high_add_nat hz i k), ih,
      pow_succ', push_mul]

lemma variation : ∃ F, B.Variation 0 f F := Pairing.variation t.pos t.horiz

/-- Matrix bound in coordinates normalized at z, for moderately many powers. -/
lemma powers (v : B.Variation 0 f F) :
    ∃ C : ℝ, ∃ δ > (0 : ℝ), ∀ z g, High 0 z → B.Gauge F (f z) g →
      ∀ i (k : ℕ), k ≤ δ * (z i).im → ‖g⁻¹ * T i ^ k * g‖ ≤ C := by
  obtain ⟨δ,hδ,h⟩ := v.length_step
  obtain ⟨C,hC⟩ := v.ref.length_bounded
  refine ⟨C,δ,hδ,?_⟩
  intro z g hz hg i k hk
  apply hC
  intro x
  let w := z + Pi.single i k
  have gauge : B.Gauge (f z) (f w) (T i ^ k) :=
    ⟨(t.isom i).pow k,(t.step_nat hz i k).symm⟩
  have close j : ‖w j - z j‖ ≤ δ * ((z j).im - 0) := by
    by_cases e : j = i
    · simpa [w,e] using hk
    · simpa [w,e] using mul_nonneg hδ.le (hz j).le
  rw [← hg.length v.ref, mulVec_mulVec, ← mul_assoc, ← mul_assoc,
    mat_mul_inv hg.unit, one_mul, ← mulVec_mulVec]
  exact (h z w hz close _).trans_eq (by rw [gauge.length (v.pos z hz), hg.length v.ref])

end Tube

private abbrev integralM (n : Type) [DecidableEq n] [Fintype n] : Subring (Mat n) :=
  (Int.castRingHom ℂ).mapMatrix.range

omit [DecidableEq n] in
private lemma trace_int (x : Matrix n n ℤ) :
    trace (x.map (Int.castRingHom ℂ)) = (↑(trace x : ℤ) : ℂ) := by simp [trace]

private lemma small_nil :
    ∃ ε > (0 : ℝ), ∀ x ∈ integralM n, ∀ g, IsUnit g → ‖g⁻¹ * x * g‖ < ε → IsNilpotent x := by
  have ev : ∀ᶠ y : Mat n in 𝓝 0, ‖trace y‖ < 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  obtain ⟨ε,hε,h⟩ := Metric.nhds_basis_ball.eventually_iff.mp ev
  refine ⟨min ε 1, by positivity, ?_⟩
  intro x hx g hg hy
  rw [lt_min_iff] at hy
  rw [SpecCycle.matrix_nilpotent_iff_trace_pow]
  intro k
  let y := g⁻¹ * x * g
  have sc : SemiconjBy g y x := by
    unfold SemiconjBy y
    rw [← mul_assoc, ← mul_assoc, mat_mul_inv hg, one_mul]
  have hk : trace (x ^ (k+1)) = trace (y ^ (k+1)) := by
    rw [← mul_one (x ^ _), ← mat_mul_inv hg, ← mul_assoc, ← (sc.pow_right _).eq,
      trace_mul_cycle, mat_inv_mul hg, one_mul]
  have hh : ‖trace (x ^ (k+1))‖ < 1 := by
    rw [hk]
    apply h
    rw [mem_ball_zero_iff]
    exact (norm_pow_le' _ (by omega)).trans_lt
      ((pow_le_of_le_one (norm_nonneg _) hy.2.le (by omega)).trans_lt hy.1)
  obtain ⟨z,hz⟩ := (integralM n).pow_mem hx (k+1)
  rw [← hz, RingHom.mapMatrix_apply, trace_int] at hh ⊢
  rw [Complex.norm_intCast] at hh
  have : |trace z| < 1 := by exact_mod_cast hh
  rw [abs_lt] at this
  simp [show trace z = 0 by omega]

private lemma close_pair {X : Type*} [PseudoMetricSpace X] {s : Set X} (hs : IsCompact s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ y : ℕ → X, (∀ k ≤ K, y k ∈ s) → ∃ j l, j < l ∧ dist (y l) (y j) < ε := by
  obtain ⟨t,_,ft,h⟩ := hs.finite_cover_balls (half_pos hε)
  let := ft.fintype
  refine ⟨Fintype.card t, fun y hy => ?_⟩
  have hit (k : Fin (Fintype.card t + 1)) : ∃ p : t, dist (y k) p < ε/2 :=
    let ⟨p,hp,hd⟩ := Set.mem_iUnion₂.mp (h (hy k (by omega)))
    ⟨⟨p,hp⟩,hd⟩
  choose p hp using hit
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp)
  have d : dist (y i) (y j) < ε := (dist_triangle_right _ _ (p i : X)).trans_lt
    ((add_lt_add (hp i) (e.symm ▸ hp j)).trans_eq (add_halves _))
  rcases ne.lt_or_gt with l|l
  · exact ⟨i,j,l,by rwa [dist_comm]⟩
  · exact ⟨j,i,l,d⟩

private lemma Tube.unipotent (t : B.Tube T f) (hint : ∀ i, T i ∈ integralM n) :
    ∃ k : ℕ, 0 < k ∧ ∀ i, IsNilpotent (T i ^ k - 1) := by
  obtain ⟨F,v⟩ := t.variation
  obtain ⟨C,δ,hδ,h⟩ := t.powers v
  obtain ⟨ε,hε,hnil⟩ := small_nil (n := n)
  obtain ⟨K,hK⟩ := close_pair (isCompact_closedBall (0 : r → Mat n) (max C 0)) hε
  obtain ⟨z,hz⟩ := high_nonempty (r := r) (K/δ)
  have hz' := hz.mono (show 0 ≤ K/δ by positivity)
  obtain ⟨g,hg⟩ := v.gauge z hz'
  let y (k : ℕ) (i : r) := g⁻¹ * T i ^ k * g
  obtain ⟨j,l,hjl,hd⟩ := hK y (by
    intro k hk
    rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (le_max_right ..)]
    exact fun i => le_max_of_le_left (h z g hz' hg i k ((Nat.cast_le.mpr hk).trans
      ((div_lt_iff₀' hδ).mp (hz i)).le)))
  refine ⟨l-j,by omega,fun i => ?_⟩
  have nil : IsNilpotent (T i ^ l - T i ^ j) := hnil _
    (sub_mem (pow_mem (hint i) _) (pow_mem (hint i) _)) g hg.unit (by
      rw [dist_eq_norm, pi_norm_lt_iff hε] at hd
      rw [mul_sub,sub_mul]
      exact hd i)
  obtain ⟨a,ha⟩ := nil
  refine ⟨a, (((t.isom i).isUnit.pow j).pow a).mul_left_inj.mp ?_⟩
  have cm := (((Commute.refl (T i)).pow_pow (l-j) j).sub_left (Commute.one_left _))
  rwa [zero_mul, ← cm.mul_pow, sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hjl.le]

open Groups

private lemma exp_eq_nil {x : Mat n} (hx : IsNilpotent x) :
    exp x = (nilExp x).val :=
  (Grid.exp_of_pow_zero ℚ (isNilpotent_iff_pow_card.mp hx)).trans (nilExp_val_sum hx).symm

/-- Same polynomial as `nilLog`. -/
private def ll (x : Mat n) :=
  ∑ i ∈ Finset.range (Fintype.card n), ((-1 : ℚ) ^ (i+1) / i) • (x - 1) ^ i

private lemma ll_sc {x y : Mat n} (sc : SemiconjBy g x y) :
    SemiconjBy g (ll x) (ll y) := by
  rw [SemiconjBy,ll,ll,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ =>
    (((sc.sub_right (SemiconjBy.one_right g)).pow_right i).smul_right _).eq

private lemma ll_val (u : GL n ℂ) : ll u.val = nilLog u := rfl

private lemma skew_log {u : GL n ℂ} (hu : B.Isom u.val) (hun : IsUnip u) :
    B.Skew (nilLog u) := by
  have sc : SemiconjBy B.Q (u⁻¹).val u.valᴴ := by
    rw [SemiconjBy]
    conv_lhs => rw [← hu]
    rw [mul_assoc,Units.mul_inv,mul_one]
  have e := (ll_sc sc).eq
  have adj : ll u.valᴴ = (ll u.val)ᴴ := by simp [ll, conjTranspose_sum,conjTranspose_pow]
  rw [adj,ll_val,ll_val,nilLog_inv hun,mul_neg] at e
  rw [Skew, ← e,neg_add_cancel]

private lemma rat_log {u : GL n ℂ} (hu : u.val ∈ integralM n) :
    IsRationalPoint ℚ (nilLog u) := by
  intro σ _
  change (nilLog u).map σ.toRingHom = _
  rw [← nilLog_map]
  congr 1
  apply Units.ext
  change u.val.map σ.toRingHom = u.val
  obtain ⟨x,hx⟩ := hu
  rw [← hx, RingHom.mapMatrix_apply]
  ext
  simp

omit [DecidableEq r] [Fintype r] in
private lemma high_cover (hz : High 0 z) {k : ℕ} (hk : 0 < k) :
    High 0 ((k : ℂ) • z) := by
  intro i
  simpa using mul_pos (show 0 < (k : ℝ) by positivity) (hz i)

lemma Tube.cover (t : B.Tube T f) {k : ℕ} (hk : 0 < k) :
    B.Tube (fun i => T i ^ k) (fun z => f ((k : ℂ) • z)) where
  isom i := (t.isom i).pow k
  comm i j := (t.comm i j).pow_pow ..
  pos _ hz := t.pos _ (high_cover hz hk)
  horiz _ hz := (t.horiz _ (high_cover hz hk)).comp
    (by change AnalyticAt ℂ (fun z => (k : ℂ) • z) _; fun_prop)
  step z hz i := by
    rw [smul_add, show (k : ℂ) • Pi.single i (1 : ℂ) = Pi.single i k by ext; simp [Pi.single_apply]]
    exact t.step_nat (high_cover hz hk) i k

end Pairing

open Pairing Matrix Filter Groups NormedSpace

open scoped Matrix.Norms.Operator

theorem LocalCDK.assemblyStep (he : CornerExtension) (hb : CornerBound) :
    LocalCDK := by
  intro r n _ _ _ _ B T f t hr hi hp
  have hint i : T i ∈ integralM n := by
    choose z hz using hi i
    exact ⟨of z, by ext; simpa [RingHom.mapMatrix_apply] using hz _ _⟩
  obtain ⟨k,hk,hun⟩ := t.unipotent hint
  let u (i : r) : GL n ℂ := ((t.isom i).isUnit.pow k).unit
  have hu i : IsUnip (u i) := hun i
  let N i := nilLog (u i)
  have hlog : B.Logs N := {
    nil i := isNilpotent_nilLog (hu i)
    comm i j := commute_nilLog ((commute_nilLog ((t.comm j i).pow_pow k k)
      (g := u i)).symm)
    skew i := skew_log ((t.isom i).pow k) (hu i)
  }
  have hexp i : exp (N i) = T i ^ k := by
    rw [exp_eq_nil (hlog.nil i), nilExp_nilLog (hu i)]
    rfl
  have rat i : IsRationalPoint ℚ (N i) := rat_log (pow_mem (hint i) k)
  obtain ⟨G,hG,h⟩ := he B N (fun z => f ((k : ℂ) • z)) hlog (by rw [funext hexp]; exact t.cover hk)
  refine ⟨k,N,G,hk,rat,?_,hexp,hG,h,hb B N G _ hG hr rat ?_⟩
  · intro i h1
    have e : u i = 1 := Units.ext (show T i ^ k = 1 by rw [h1,one_pow])
    simp [N,e,nilLog_one]
  · exact ((eventually_high 0).mono fun z hz => hp _ (high_cover hz hk)).and h

namespace Pairing

open Topology

variable {r n : Type} [DecidableEq r] [Fintype r] [DecidableEq n] [Fintype n]
  {B : Pairing n} {F : Filtration n} {f : (r → ℂ) → Filtration n} {N : r → Mat n}
  {z : r → ℂ} {g : Mat n}

/-- Unified data for the extension argument. -/
structure LogTube (B : Pairing n) (N : r → Mat n) (f : (r → ℂ) → Filtration n)
    (F : Filtration n) : Prop where
  logs : B.Logs N
  tube : B.Tube (fun i => exp (N i)) f
  variation : B.Variation 0 f F

private lemma ll_exp {x : Mat n} (hx : IsNilpotent x) (hg : IsUnit g) :
    ll (g⁻¹ * exp x * g) = g⁻¹ * x * g := by
  apply hg.mul_right_inj.mp
  have sc : SemiconjBy g (g⁻¹ * exp x * g) (exp x) := by
    rw [SemiconjBy, ← mul_assoc, ← mul_assoc, mat_mul_inv hg, one_mul]
  rw [(ll_sc sc).eq, exp_eq_nil hx,ll_val,nilLog_nilExp hx,
    ← mul_assoc, ← mul_assoc, mat_mul_inv hg, one_mul]

private lemma ll_small (C : ℝ) {U : Set (Mat n)} (hu : U ∈ 𝓝 1) :
    ∃ ε > (0 : ℝ), ∀ a : ℂ, ‖a‖ < ε → ∀ m, ‖m‖ ≤ C → exp (a • ll m) ∈ U := by
  have c : Continuous (fun p : ℂ × Mat n => exp (p.1 • ll p.2)) := by
    apply exp_continuous.comp
    unfold ll; fun_prop
  obtain ⟨A,S,o,_,ha,hs,h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := 0)) (isCompact_closedBall 0 C)
    ((isOpen_interior (s := U)).preimage c) (by
      rintro ⟨_,m⟩ ⟨rfl,_⟩; simpa using mem_interior_iff_mem_nhds.mpr hu)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds (ha rfl))
  exact ⟨ε,hε,fun a na m nm => interior_subset (h (a := (a,m))
    ⟨he (mem_ball_zero_iff.mpr na),hs (mem_closedBall_zero_iff.mpr nm)⟩)⟩

lemma LogTube.shift_small (d : B.LogTube N f F) {U : Set (Mat n)} (hu : U ∈ 𝓝 1) :
    ∃ δ > (0 : ℝ), ∀ᶠ z in deep r, ∀ g, B.Gauge F (f z) g →
      ∀ i (a : ℂ), ‖a‖ ≤ δ * (z i).im → g⁻¹ * shift N (Pi.single i a) * g ∈ U := by
  obtain ⟨C,δ,hδ,h⟩ := d.tube.powers d.variation
  obtain ⟨ε,hε,he⟩ := ll_small C hu
  refine ⟨ε * δ / 2, by positivity, ?_⟩
  filter_upwards [eventually_high 0,eventually_high (2/δ)] with z hz hz' g hg i a ha
  let k := ⌊δ * (z i).im⌋₊
  have two := (div_lt_iff₀' hδ).mp (hz' i)
  have hk : δ * (z i).im / 2 < k := lt_trans (by linarith) (Nat.sub_one_lt_floor _)
  have kp : (0 : ℝ) < k := by linarith
  have kn : (k : ℂ) ≠ 0 := by exact_mod_cast kp.ne'
  have small : ‖a / (k : ℂ)‖ < ε := by
    rw [norm_div, Complex.norm_natCast, div_lt_iff₀ kp]
    exact ha.trans_lt (by linarith only [mul_lt_mul_of_pos_left hk hε])
  have out := he _ small _ (h z g hz hg i k (Nat.floor_le (by linarith)))
  rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, ll_exp ((d.logs.nil i).smul _) hg.unit,
    ← smul_mul_assoc, ← mul_smul_comm, smul_smul, div_mul_cancel₀ _ kn,
    Matrix.exp_conj' _ _ hg.unit] at out
  rwa [shift,pencil_single]

/-- Untwisted filtration. -/
def untwist (N : r → Mat n) (f : (r → ℂ) → Filtration n) (z : r → ℂ) :=
  push (shift N (-z)) (f z)

namespace LogTube

variable (d : B.LogTube N f F)

/-- Gauge in untwisted coordinates. -/
def Frame (_d : B.LogTube N f F) (z : r → ℂ) (A : Mat n) :=
  B.Gauge F (f z) (shift N z * A)

include d

lemma frame (hz : High 0 z) : ∃ A, d.Frame z A := by
  obtain ⟨g,hg⟩ := d.variation.gauge z hz
  exact ⟨(shift N z)⁻¹ * g, by rw [Frame, ← mul_assoc, mat_mul_inv (shift_unit ..), one_mul]; exact hg⟩

variable {A : Mat n} {d}

lemma Frame.unit (ha : d.Frame z A) : IsUnit A :=
  isUnit_of_mul_isUnit_right (Gauge.unit ha)

lemma Frame.eqn (ha : d.Frame z A) : untwist N f z = push A F := by
  rw [untwist, ← Gauge.push ha, ← push_mul, ← mul_assoc, shift_neg, mat_inv_mul (shift_unit ..), one_mul]

variable (d)

omit d [DecidableEq r] in
lemma retwist (N : r → Mat n) (f : (r → ℂ) → Filtration n) (z) : push (shift N z) (untwist N f z) = f z := by
  rw [untwist, ← push_mul, shift_neg, mat_mul_inv (shift_unit ..), push_one]

lemma framed (hz : High 0 z) : FramedAt (untwist N f) z :=
  (FramedAt.of_horizontal (d.tube.horiz z hz)
    (((isOpen_high 0).eventually_mem hz).mono d.tube.pos)).push
    ((analytic_shift N _).comp analyticAt_id.neg) (shift_unit ..)

lemma periodic_nat (hz : High 0 z) (i : r) (k : ℕ) :
    untwist N f (z + Pi.single i k) = untwist N f z := by
  have e : shift N (Pi.single i k) = exp (N i) ^ k := by
    rw [shift,pencil_single,Nat.cast_smul_eq_nsmul,Matrix.exp_nsmul]
  rw [untwist,d.tube.step_nat hz, ← e, ← push_mul, ← d.logs.shift_add]
  simp [untwist]

lemma periodic {w : r → ℂ} (hz : High 0 z) (hw : High 0 w) (e : qexp z = qexp w) :
    untwist N f z = untwist N f w := by
  have all x (hx : High 0 x) (p : r → ℕ) :
      untwist N f (x + fun i => (p i : ℂ)) = untwist N f x := by
    rw [show (fun i => (p i : ℂ)) = ∑ i, Pi.single i (p i : ℂ) by ext; simp]
    induction (Finset.univ (α := r)) using Finset.induction_on generalizing x with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, ← add_assoc,ih _ (high_add_nat hx i _),d.periodic_nat hx]
  choose k hk using qexp_eq_iff.mp e
  rw [← all z hz (fun i => (-k i).toNat), ← all w hw (fun i => (k i).toNat)]
  congr 1
  funext i
  rw [Pi.add_apply, Pi.add_apply,hk,add_assoc]
  congr 1
  exact_mod_cast (sub_eq_iff_eq_add.mp (Int.toNat_sub_toNat_neg _)).symm

/-- Passing to a close frame in one coordinate. -/
lemma step {U : Set (Mat n)} (hu : U ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ z in deep r, ∀ A, d.Frame z A →
      ∀ i (a : ℂ), ‖a‖ ≤ δ * (z i).im →
        High 0 (z + Pi.single i a) ∧
        ∃ m ∈ U, d.Frame (z + Pi.single i a) (A*m) := by
  obtain ⟨S,hS,V,hV,sub⟩ := mem_nhds_prod_iff.mp
    ((continuous_mul.tendsto ((1 : Mat n),1)) (show U ∈ 𝓝 (1*1) by simpa))
  obtain ⟨δ,hδ,hδ1,mv⟩ := d.variation.step hV
  obtain ⟨ε,hε,h⟩ := d.shift_small hS
  refine ⟨min δ ε,lt_min hδ hε,(min_le_left ..).trans_lt hδ1,?_⟩
  filter_upwards [eventually_high 0,h] with z hz hs A hA i a ha
  let g := shift N z * A
  let p : r → ℂ := Pi.single i a
  obtain ⟨hw,m,hm,gw⟩ := mv z (z+p) g hz hA (by
    intro j
    by_cases e : j = i
    · simpa [p,e] using ha.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (hz i).le)
    · simpa [p,e] using mul_nonneg hδ.le (hz j).le)
  let q := g⁻¹ * shift N (-p) * g
  have qS : q ∈ S := by
    unfold q p
    rw [← Pi.single_neg]
    apply hs g hA
    rw [norm_neg]
    exact ha.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (hz i).le)
  refine ⟨hw,q*m,sub (a := (q,m)) ⟨qS,hm⟩,?_⟩
  have aux : shift N (z+p) * A = shift N p * g := by
    rw [add_comm,d.logs.shift_add,mul_assoc]
  change d.Frame (z+p) _
  rw [Frame, ← mul_assoc,aux]
  unfold q
  have gu : IsUnit g := Gauge.unit hA
  simp only [← mul_assoc]
  rw [mul_assoc _ g g⁻¹,mat_mul_inv gu,mul_one,shift_neg,mat_mul_inv (shift_unit ..),one_mul]
  exact gw

end LogTube
end Pairing

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
