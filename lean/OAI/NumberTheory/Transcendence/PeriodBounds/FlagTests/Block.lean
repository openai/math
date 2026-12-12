module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Width
import Mathlib.Data.Nat.Factorization.Root

/-!
# Blocking

A parameter reduction for simultaneous width tests. Countably many
register schedules suffice for a distance-agreement test extending to
*all* warm registers. As in Conjecture.Template.Width, pad by a small rate,
use contraction's square-root bound there, then send this rate to zero.
To simultaneously handle mixed radices we use a flooring-root blocking
trick. There is no need to commit in advance even to a rate bound or a
finite set of primes.

Builds on Conjecture.Template.Width.Rate and .Dense. Arithmetic rounding adapts
Adelic.Detector.Height.Redeem.rounding; see there and project credits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Block
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit
open Filter Topology

variable {ι : Type} {m : ValuedScale ι}

/-- Split up a smooth dimension into a block power times a residual
of controlled width. -/
lemma round {L d : ℕ} (hl : 0 < L) (hd : 0 < d) (hv : ∃ n : ℕ, d ∣ L^n)
    {k : ℕ} (hk : 0 < k) : ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ d = q^k * r ∧ r ≤ L^k := by
  obtain ⟨r,hr⟩ := Nat.floorRoot_pow_dvd (n := k) (a := d)
  let q := Nat.floorRoot k d
  have hq : 0 < q := Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨hk.ne',hd.ne'⟩)
  refine ⟨q,r,hq,Nat.pos_of_dvd_of_pos (hr.symm ▸ dvd_mul_left r (q^k)) hd,hr,?_⟩
  have h : d ∣ (q*L)^k := by
    obtain ⟨n, hn⟩ := hv
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p a hp ha
    rcases eq_or_ne a 0 with rfl | ne
    · simp
    have pd : p ∣ L := hp.dvd_of_dvd_pow
      ((dvd_pow_self p ne).trans <| ha.trans hn)
    have qd : p ^ (a/k) ∣ q := by
      apply Nat.pow_dvd_iff_dvd_floorRoot.mp
      rw [← pow_mul]
      exact (pow_dvd_pow _ (Nat.div_mul_le_self _ _)).trans ha
    have ak : a < (a/k + 1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
    apply (pow_dvd_pow _ ak.le).trans
    rw [pow_mul,pow_succ]
    exact pow_dvd_pow_of_dvd (mul_dvd_mul qd pd) _
  apply le_of_mul_le_mul_left _ (pow_pos hq k)
  rw [← hr, ← mul_pow]
  exact Nat.le_of_dvd (pow_pos (mul_pos hq hl) _) h

/-- Package an arbitrary positive dimension schedule as a register. -/
abbrev reg (m : ValuedScale ι) (q : ι → ℕ) (hq : ∀ i, 0 < q i) : Safe m :=
  letI _aux (i) : NeZero (q i) := ⟨(hq i).ne'⟩
  .mkOf m (fun i => Fin (q i))

lemma card_reg (q : ι → ℕ) (hq) (i : ι) :
    Fintype.card (reg m q hq i) = q i := Fintype.card_fin _

/-- A warm register is the square of a warm register times a residual
of uniformly bounded dimension. -/
lemma halves {X : Safe m} (h : X.Warm) :
    ∃ Y Z : Safe m, Y.Warm ∧ Z.Warm ∧ Z.HasRate 0 ∧
      (∃ C, ∀ i, Z.dim i ≤ C) ∧ Nonempty (∀ i, (Y i × Y i) × Z i ≃ X i) := by
  obtain ⟨L,hl,hx⟩ := h.smooth
  choose q r hq hr hd bound using fun i => round hl.pos Fintype.card_pos
    (hx i) (by decide : 0 < 2)
  let Y := reg m q hq
  let Z := reg m r hr
  have le i : Z.dim i ≤ ↑(L^2 : ℕ) := by
    unfold Frame.dim
    rw [card_reg]
    exact Nat.cast_le.mpr (bound i)
  refine ⟨Y,Z,h.of_dvd fun i => ?_,h.of_dvd fun i => ?_,
    Safe.hasRate_zero _ (.of_forall le), ⟨_,le⟩,
    ⟨fun i => Fintype.equivOfCardEq ?_⟩⟩
  · rw [hd, card_reg, pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  · rw [hd, card_reg]; exact dvd_mul_left ..
  · rw [Fintype.card_prod, Fintype.card_prod, card_reg, card_reg, hd, pow_two]

def precision (n : ℕ) : ℝ := ((n:ℝ) + 1)⁻¹

lemma pos_precision (n : ℕ) : 0 < precision n := by unfold precision; positivity

/-- A block count realizing the indicated precision. -/
def count (n : ℕ) (s : ℝ) : ℕ := ⌊precision n * (s ^ 2)⁻¹⌋₊ + 1

lemma count_pos (n : ℕ) (s : ℝ) : 0 < count n s := Nat.succ_pos _

lemma tends_count (m : ValuedScale ι) (n : ℕ) :
    Tendsto (fun i => m.step i ^ 2 * count n (m.step i)) m.U (𝓝 (precision n)) := by
  have s : Tendsto (fun i => m.step i ^ 2) m.U (𝓝 0) := by
    simpa using m.step_zero.pow 2
  have t : Tendsto (fun i => (m.step i ^ 2)⁻¹) m.U atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨s, .of_forall fun i => pow_pos (m.step_pos i) _⟩)
  have k := ((tendsto_nat_floor_mul_div_atTop (pos_precision n).le).comp t).add s
  rw [add_zero] at k
  apply k.congr
  intro i
  simp [count, mul_comm, mul_add]

/-- A test register. -/
abbrev test (m : ValuedScale ι) (n : ℕ) (Q : ℕ) (h : 0 < Q) : Safe m :=
  reg m (fun i => Q ^ count n (m.step i)) (fun _ => pow_pos h _)

lemma test_warm (m : ValuedScale ι) (n : ℕ) {Q : ℕ} (h : m.fire.Allows Q) :
    (test m n Q h.pos).Warm := by
  have hd (i : ι) : Fintype.card (test m n Q h.pos i) = Q ^ count n (m.step i) :=
    card_reg _ _ _
  exact (Safe.hasRate_pow hd (tends_count _ _)).warm_pow h fun i => ⟨_,hd i⟩

/-- Scalar test on registers with controlled change when padding. -/
structure Test (m : ValuedScale ι) (K : ℝ) where
  val (X : Safe m) (hX : X.Warm) : ℝ
  equiv {X Y : Safe m} (hX : X.Warm) (hY : Y.Warm) (e : ∀ i, X i ≃ Y i) :
    val X hX = val Y hY
  pad {X Y : Safe m} (hX : X.Warm) (hY : Y.Warm) :
    dist (val X hX) (val _ (hX.pair hY)) ≤ K * Real.sqrt Y.rate

namespace Test

variable {X Y : Safe m} {K : ℝ}

private lemma aux (h : X.Warm) (p : ι → Prop) [DecidablePred p] (hp : ∀ᶠ i in m.U, p i) :
    ∃ Z : Safe m, Z.Warm ∧ Z.rate = 0 ∧
      ∀ i, Fintype.card (Z i) = if p i then 1 else Fintype.card (X i) := by
  let Z := reg m (fun i => if p i then 1 else Fintype.card (X i)) (fun i => by
    split
    · exact Nat.one_pos
    · exact Fintype.card_pos)
  refine ⟨Z,h.of_dvd (fun i => ?_),(Safe.hasRate_zero 1 ?_).rate,card_reg _ _⟩
  · rw [card_reg]; split <;> simp
  · filter_upwards [hp] with i hi
    rw [Frame.dim, card_reg, ite_eq_left hi, Nat.cast_one]

lemma congr (T : Test m K) (hX : X.Warm) (hY : Y.Warm)
    (he : ∀ᶠ i in m.U, Fintype.card (X i) = Fintype.card (Y i)) :
    T.val X hX = T.val Y hY := by
  obtain ⟨A,hA,ha,h₁⟩ := aux hX _ he
  obtain ⟨B,hB,hb,h₂⟩ := aux hY _ he
  have eq := T.equiv (hX.pair hB) (hY.pair hA) fun i => Fintype.equivOfCardEq (by
    change Fintype.card (X i × B i) = Fintype.card (Y i × A i)
    rw [Fintype.card_prod,Fintype.card_prod,h₁,h₂]
    split
    · rename_i e; rw [e]
    · exact mul_comm _ _)
  apply dist_le_zero.mp
  refine (dist_triangle _ (T.val _ (hX.pair hB)) _).trans ?_
  have k := T.pad hY hA
  rw [←eq, dist_comm] at k
  refine (add_le_add (T.pad hX hB) k).trans ?_
  simp [ha,hb]

private lemma freeze {q : ι → ℕ} {n : ℕ} (hq : ∀ i, 0 < q i)
    (dd : ∀ i, Fintype.card (X i) = q i ^ count n (m.step i)) (h : X.Warm) :
    ∃ Q, ∀ᶠ i in m.U, q i = Q := by
  have l : Tendsto (fun i => Real.log (q i)) m.U (𝓝 (X.rate / precision n)) := by
    refine (Tendsto.div h.hasRate (tends_count m n) (pos_precision n).ne').congr fun i => ?_
    change (m.step i ^ 2 * Real.log (X.dim i)) / (m.step i ^ 2 * count n (m.step i)) = _
    rw [Frame.dim, dd, Nat.cast_pow, Real.log_pow, ← mul_assoc, mul_div_cancel_left₀]
    exact mul_ne_zero (pow_ne_zero _ (m.step_pos i).ne') (Nat.cast_ne_zero.mpr (count_pos ..).ne')
  let c := X.rate / precision n + 1
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp c)
  have b : ∀ᶠ i in m.U, q i ∈ Set.Iic N := by
    filter_upwards [l.eventually (ge_mem_nhds (lt_add_one _))] with i hi
    exact Nat.cast_le.mp (((Real.log_le_iff_le_exp (Nat.cast_pos.mpr (hq i))).mp hi).trans hN.le)
  obtain ⟨Q,-,hQ⟩ := (Set.finite_Iic N).isCompact.ultrafilter_le_nhds
    (m.U.map q) (le_principal_iff.mpr b)
  exact ⟨Q,hQ (show {Q} ∈ 𝓝 Q from (isOpen_discrete _).mem_nhds rfl)⟩

/-- If a register test is zero at all blocks, it is identically
zero on warm registers. -/
lemma zero (T : Test m K) (hk : 0 ≤ K)
    (ht : ∀ n Q (hQ : m.fire.Allows Q), T.val _ (test_warm m n hQ) = 0)
    (X : Safe m) (hX : X.Warm) : T.val X hX = 0 := by
  obtain ⟨L,hL,hx⟩ := hX.smooth
  have lim : Tendsto (fun n => K * Real.sqrt (precision n * Real.log L)) atTop (𝓝 0) := by
    have e : Tendsto precision atTop (𝓝 0) := by
      unfold precision
      simpa only [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using (e.mul_const (Real.log L)).sqrt.const_mul K
  symm
  refine dist_le_zero.mp (ge_of_tendsto' lim (fun n => ?_))
  choose q r hq hr hd bound using fun i => round hL.pos Fintype.card_pos
    (hx i) (count_pos n (m.step i))
  let Y := reg m (fun i => q i ^ count n (m.step i)) (fun i => pow_pos (hq i) _)
  let Z := reg m r hr
  have hY : Y.Warm := hX.of_dvd (by intro i; rw [hd, card_reg]; exact dvd_mul_right ..)
  have hZ : Z.Warm := hX.of_dvd (by intro i; rw [hd, card_reg]; exact dvd_mul_left ..)
  obtain ⟨Q,hQ⟩ := freeze hq (n := n) (card_reg _ _) hY
  have h : m.fire.Allows Q := by
    obtain ⟨i,e⟩ := hQ.exists
    apply (hY.allows i).of_dvd
    rw [card_reg, e]
    exact dvd_pow_self _ (count_pos ..).ne'
  have y : T.val _ hY = 0 := by
    rw [← ht n Q h]
    apply T.congr
    filter_upwards [hQ] with i e
    change Fintype.card (Fin _) = Fintype.card (Fin _)
    simp only [Fintype.card_fin, e]
  rw [← y, T.equiv hX (hY.pair hZ) (fun i => Fintype.equivOfCardEq (by
      change _ = Fintype.card (Y i × Z i)
      rw [hd, Fintype.card_prod, card_reg, card_reg]))]
  refine (T.pad hY hZ).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hk)
  refine le_of_tendsto_of_tendsto' hZ.hasRate
    ((tends_count m n).mul_const (Real.log L)) fun i => ?_
  rw [mul_assoc, ← Real.log_pow, ← Nat.cast_pow]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (Z.dim_pos i) ?_) (sq_nonneg _)
  rw [Frame.dim, card_reg]
  exact Nat.cast_le.mpr (bound i)

end Test
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Block
