module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Bank.Silver
public import OAI.NumberTheory.Langlands.LatticeModifications.WorthBasic

/-! Coupon aiming. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}

open Worth Pillar Epic.Crate

def target (n : ℕ) (j : ℝ) : ℝ := ↑(yaw n) * j

lemma target_band {j : ℝ} (hj : 0 ≤ j) (n) : target n j ∈ Set.Icc 0 j :=
  ⟨mul_nonneg (Rat.cast_nonneg.mpr (yaw_nonneg _)) hj, mul_le_of_le_one_left hj
    (by exact_mod_cast (yaw_lt_one n).le)⟩

lemma target_limit (j : ℝ) : Tendsto (fun n => target n j) atTop (𝓝 j) := by
  simpa only [target,one_mul] using yaw_tendsto.mul_const j

def aim (e : Eagle s Ω) (n : ℕ) (j w : ℝ) : ℝ :=
  target n j + w / e.depth n

lemma aim_pos (v : e.Valid) {j w : ℝ} (hj : 0 ≤ j) (hw : 0 ≤ w) (n) :
    0 ≤ aim e n j w :=
  add_nonneg (target_band hj n).1 (div_nonneg hw (v.air.depth_pos n).le)

lemma seasons (j : ℝ) : Tendsto (fun n : ℕ => (n,j)) atTop (atTop ×ˢ 𝓝 j) :=
  tendsto_id.prodMk tendsto_const_nhds

lemma cheap (v : e.Valid) {j : ℝ} (hj : 0 < j) {g : e.O.Fee} (hg : g ∈ e.O.costs) :
    ∀ᶠ n in atTop, ∀ K, SmallFee (e.coupon n K j g) :=
  (seasons j).eventually (coupon_small v hj hg)

namespace Bank

variable [Serre.Available.{0}] [PrintingKit] (B : Bank Q paint)
include B

lemma cash (d : Bool) {f} (hf : e.P.O.Valid f) (cost : e.via d f ∈ e.O.costs)
    {w j : ℝ} (hw : 0 ≤ w) (hj : 0 < j) :
    ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 j, ∀ K a m, Fly Q a m →
      (lens Q a d f).M ⊓ deadline Q a q.1 K q.2 (addC (e.via d f) w) =
        (lens Q a d f).L K (aim e q.1 q.2 w) (e.depth q.1) := by
  have v := B.basic.eagle
  filter_upwards [coupon_small v hj (v.usable.sound.shift_mem cost w),
    B.cone.displacement d f hf w hj,
    tendsto_snd.eventually (le_mem_nhds hj)] with q k p hj' K a m z
  let hm := toll_small (d := d) v hf
  apply Eq.trans (z.famous.ballad_inf hm (k K)).symm
  refine (z.common
    (end_small v hf (aim_pos v hj' hw q.1) (v.air.depth_pos q.1).le)
    (hm.sup (k K)) ?_).symm
  filter_upwards [B.go z,p K] with i ok g
  exact g _ ok

lemma cash_zero (d : Bool) {f} (hf : e.P.O.Valid f) (cost : e.via d f ∈ e.O.costs)
    {j : ℝ} (hj : 0 < j) :
    ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 j, ∀ K a m, Fly Q a m →
      (lens Q a d f).M ⊓ deadline Q a q.1 K q.2 (e.via d f) =
        (lens Q a d f).L K (target q.1 q.2) (e.depth q.1) := by
  have h : addC (e.via d f) 0 = e.via d f := funext fun _ => add_zero _
  simpa only [aim,zero_div,add_zero,h] using B.cash d hf cost le_rfl hj

lemma slot_joint (d : Bool) {j : ℝ} (hj : 0 < j) :
    ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 j, ∀ K a m, Fly Q a m →
      deadline Q a q.1 K q.2 0 = (lens Q a d 0).L K (target q.1 q.2) (e.depth q.1) := by
  filter_upwards [B.cash_zero d .zero (show (0 : e.O.Fee) ∈ _ from e.O.costs.zero_mem) hj,
    coupon_small B.basic.eagle hj e.O.costs.zero_mem] with n h k K a m z
  have b : cut Q a (e.toll d 0) = head Q a := free_head z.famous d
  rw [← h K a m z,b]
  exact (inf_eq_right.mpr (z.famous.below (k K))).symm

lemma slot (d : Bool) {j : ℝ} (hj : 0 < j) :
    ∀ᶠ n in atTop, ∀ K a m, Fly Q a m →
      deadline Q a n K j 0 = (lens Q a d 0).L K (target n j) (e.depth n) :=
  (seasons j).eventually (B.slot_joint d hj)

end Bank

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
