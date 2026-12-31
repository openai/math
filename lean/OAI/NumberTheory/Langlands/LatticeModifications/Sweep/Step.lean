module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Flex
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Seat
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Debit
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Half
import OAI.NumberTheory.Langlands.Price.Rank
import OAI.NumberTheory.Langlands.Price.D
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.IntegralBasic
import OAI.ArithmeticGeometry.Langlands.Slot.SlotAngle

/-!
# Paying for one step

The low-tail estimate. We prove that a uniform fare suffices for
the transfers in `Ticket`.

* Evaluate around the label. The target of the attachment has small
  low-tail through mid-floor by evaluation at the incoming gap.
* At the base point y the attachment also misses little rank
  in degree k, by the test that vouches and the available debit.
* The seed ensures this is a high relation all along the way, so BPF
  can carry that small cokernel to the right.
* Thus we can save a degree in the low tail, over a **fixed** evaluation
  interval. Recover the bound at both base and next gap.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot

variable {X Y : RatSlot} {G : Grid} {b : Book} {n m : ℕ}
  {K C D : ℝ} {S : X.Act ⥤ Y.Act} {err : ℝ → X.Act → ℝ} {q : Tests Y}

/-- Trivial tail at launch, by comparing to the base-price bound. -/
lemma top_tail (seat : b.Seat G Y) {p : ℝ} {A : Y.Act} (hp : |p| ≤ 3/5)
    (sl : Slim Y n p A) (mn : m ≤ n) :
    (Y.P (G.gap m)).mass ((Y.P (G.gap m)).lower (cutoff G.start) A) = 0 := by
  apply (Y.P _).mass_of_isZero
  apply (Y.P _).lower_zero
  rw [← add_sub_cancel_right (cutoff G.start) (1/262144)]
  apply high_gap seat.budget.toBoxes mn
  intro u _ _
  apply seat.budget.eval_ge u sl.1
  unfold cutoff Grid.start
  push_cast
  linarith only [(abs_le.mp hp).1, sway_le n,
    mul_le_mul_of_nonneg_left (angle_le_one I u) (Nat.cast_nonneg (α := ℝ) G.d)]

lemma launch (seat : b.Seat G Y) (gl : Glides G n S K)
    (hk : 0 ≤ K) (hd : K ≤ D) (hc : K ≤ C) (t : Transmits n S err q K D) :
    Launch G n q.port C D S err := by
  intro A p hp thin f hl hr
  have sl : Slim X (n+1) p A :=
    ⟨fun _ lt => thin.1 (by linarith only [lt, le_sway (n+1)]),
      (X.P I).low_mono thin.2 (by linarith only [le_sway (n+1)])⟩
  have he := (t sl ⟨hl, hr⟩).1
  have d := (gl.leaf t hd sl ⟨hl, hr⟩).mono (mul_le_mul_of_nonneg_right hc he) le_rfl
  have nonneg := mul_nonneg (hk.trans hc) he
  exact ⟨nonneg, mul_nonneg (hk.trans hd) ((X.P I).mass_nonneg A), d, d.mass,
    (top_tail seat hp (gl.slim sl) (Nat.zero_le n)).le.trans nonneg,
    (top_tail seat hp (gl.slim sl) le_rfl).le.trans nonneg⟩

variable {k : ℤ} {e h : ℝ}

/-- Cost covering both evaluation after the glide and the error constant. -/
def inCost (G : Grid) (b : Book) (n : ℕ) (K : ℝ) : ℝ :=
  max (b.rates.eval I (|(G.label n : ℝ)| + 3) * (K * b.rates.move (G.gap (n+1)) I)) K

lemma target_tail (x : b.Seat G X) (y : b.Seat G Y) (gl : Glides G n S K)
    (hk : 0 ≤ K)
    {p : Port X} {A : X.Act} (t : OnTrack G p (n+1) k e h A)
    (u : ℚ) (lo : (G.label n : ℝ) - 1 ≤ u) (hi : u ≤ G.label n + 3) :
    Y.Q.mass (Y.Q.lower (mid k) ((Y.Γ u).obj (S.obj A))) ≤ inCost G b n K * e := by
  have pos : 0 ≤ inCost G b n K := hk.trans (le_max_right ..)
  refine map_tail (gl.exact.comp (y.budget.exact u)) ?_ pos ?_ t.gap_tail
  · intro U hU
    refine y.budget.eval_ge u (gl.gap.ge ((X.P _).high_ge hU)) ?_
    have ulo : (G.label n : ℝ) - 3 ≤ u := by linarith only [lo]
    unfold mid cutoff
    linarith only [G.right ulo]
  · intro U
    have hu : |(u : ℝ)| ≤ |(G.label n : ℝ)| + 3 := by
      have hi' : (u : ℝ) ≤ G.label n + 3 := by exact_mod_cast hi
      have hb := abs_le.mp (le_refl (|(G.label n : ℝ)|))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine (y.budget.eval I hu (S.obj U)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) ((X.P _).mass_nonneg U))
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((gl.mass U).trans (mul_le_mul_of_nonneg_left (x.budget.move _ _ U) hk))
      (b.rates.eval_pos ..).le

/-- Recovery cost after BPF. -/
def outCost (G : Grid) (b : Book) (n m : ℕ) : ℝ :=
  b.rates.recover (G.gap m) ((G.label n : ℝ) + 2) 1 (1/4096) * (1 + b.bpfCost 3)

/-- The abstract degree advance, given the estimates on one attachment. -/
lemma advance_tail (seat : b.Seat G Y) {y : ℚ}
    (yl : G.label n ≤ y) (yr : y ≤ G.label n + 1)
    {U V B : Y.Act} (t : Y.Act.ext U V B)
    (src : ∀ u, y ≤ u → Y.Q.High (mid k) ((Y.Γ u).obj U))
    (tgt : ∀ u : ℚ, (G.label n : ℝ) - 1 ≤ u → u ≤ G.label n + 3 →
      Y.Q.mass (Y.Q.lower (mid k) ((Y.Γ u).obj V)) ≤ e)
    (start : Y.Q.r (mid k) ((Y.Γ y).obj B) ≤ e)
    (mn : m ≤ n) :
    (Y.P (G.gap m)).mass ((Y.P (G.gap m)).lower (cutoff (k-1)) B) ≤ outCost G b n m * e := by
  have he := (Y.Q.r_nonneg ..).trans start
  have pos := mul_nonneg (add_nonneg zero_le_one (seat.bpf.pos 3).le) he
  let z := G.gap m
  let x : ℝ := G.label n + 2
  obtain ⟨s, hs, recov⟩ := seat.budget.recover_lower z x zero_lt_one
    (by norm_num : (0:ℝ) < 1/4096)
  rw [← add_sub_cancel_right (cutoff (k-1)) (G.d * (1 - angle z x) + 1/4096),
    outCost, mul_assoc]
  refine recov B _ pos ?_
  intro u hu
  refine (tail_mid seat.whole (k := k) ?_ _).trans ?_
  · have hx : G.d * (1 - angle z x) < 1/524288 :=
      G.left mn (by unfold x; linarith)
    unfold cutoff
    push_cast
    linarith only [hx]
  have hy : (G.label n : ℝ) ≤ y := by exact_mod_cast yl
  have hu' := abs_lt.mp (hs u hu)
  unfold x at hu'
  have ul : y ≤ u := by
    apply yr.trans
    exact_mod_cast show (G.label n : ℝ) + 1 ≤ u by linarith only [hu'.1]
  have ur : u ≤ G.label n + 3 := by
    exact_mod_cast show (u : ℝ) ≤ G.label n + 3 by linarith only [hu'.2]
  rw [add_mul, one_mul,
    ← Y.Q.mass_lower_of_ext_high (t.map (seat.budget.exact u)) (src u ul)]
  exact add_le_add (tgt u (by linarith only [hu'.1]) ur)
    (seat.bpf.propagate (l := (G.label n : ℝ)-1) t
      (by linarith only [hy]) ul (by linarith only [hy, hu'.2])
      (fun v hv _ => src v hv) (fun v hv hj => tgt v hv (hj.trans ur)) start)

lemma flexFare (hk : 0 ≤ K) (hc : K ≤ C)
    (c0 : outCost G b n 0 * inCost G b n K ≤ C)
    (cn : outCost G b n n * inCost G b n K ≤ C) :
    FlexFare G b n K C := by
  intro X Y q S err D x seat gl hd transmits
  refine ⟨launch seat gl hk hd hc transmits, ?_⟩
  intro L p y η g β yl yr seed bare hη hg v k e h A t M pure B a f tri rel
  have le : e ≤ e + η * h := le_add_of_nonneg_right (mul_nonneg hη t.h_nonneg)
  have pos := t.e_nonneg.trans le
  have d : Debit p (n+1) e h A := t.covers
  have new : Debit q n (C * (e + η * h)) (D * (h + X.Q.mass M)) B := by
    refine (Debit.cone tri.ext (seed.debit yr seat.budget.toBoxes bare pure)
      (d.transfer gl transmits hk hd hη hg v.2.1)).mono ?_ ?_
    · rw [zero_add]
      exact mul_le_mul_of_nonneg_right hc pos
    · rw [mul_add, add_comm]
  suffices tail : ∀ m, m ≤ n → outCost G b n m * inCost G b n K ≤ C →
      (Y.P (G.gap m)).mass ((Y.P (G.gap m)).lower (cutoff (k-1)) B) ≤ C * (e + η * h) from
    ⟨mul_nonneg (hk.trans hc) pos, ((Y.P I).mass_nonneg B).trans new.mass,
      new, new.mass, tail 0 (Nat.zero_le n) c0, tail n le_rfl cn⟩
  intro m mn cm
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cm pos)
  rw [mul_assoc]
  have ki : K ≤ inCost G b n K := le_max_right ..
  have src u (hu : y ≤ u) : Y.Q.High (mid k) ((Y.Γ u).obj (L.obj M)) :=
    (seed.2 u hu).ge pure.1 (by rw [sub_zero]; exact mid_lt k)
  refine advance_tail seat yl yr tri.ext src ?_ ?_ mn
  · intro u lo hi
    exact (target_tail x seat gl hk t u lo hi).trans
      (mul_le_mul_of_nonneg_left le (hk.trans ki))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right ki pos)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (d.test hη hg v.1) hk)
    refine le_trans ?_ (v.2.2 (mid k) A)
    rw [← miss_eq (seat.budget.exact y tri) (src y le_rfl)]
    exact rel

public theorem flexAPI : FlexAPI where
  fee G b n {K} hk :=
    ⟨max K (max (outCost G b n 0 * inCost G b n K) (outCost G b n n * inCost G b n K)),
      hk.trans (le_max_left ..),
      flexFare (zero_le_one.trans hk) (le_max_left ..)
        (le_max_of_le_right (le_max_left ..)) (le_max_of_le_right (le_max_right ..))⟩

public theorem stepAPI : StepAPI := flexAPI.step

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
