module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mid.Auction
import OAI.NumberTheory.Langlands.LatticeModifications.PointFull
import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.JetLogic

/-!
# Back to leases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mid.Auction

open CategoryTheory.Langlands

open Filter Topology
open scoped Ac

variable [GenericKit.{0}] {I : Type} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {X : I → Type}

variable [Serre.Available.{0}] [U.CI] {Z : Zone X}
section
variable (b : Auction C U Z)
  (d : Depth U) (v : Viewport U) {r : ℝ} (hr : 0 < r) (e : ∀ i, v.width i * r = d.t i)
include hr e

omit hr [U.CI] in
private lemma limit {a} (ha : b.c.Affordable U a) (j : ℝ) :
    Tendsto (b.price d a j) U.f (𝓝 (rk (b.c.parcel v a (j*r)) / (r*b.s))) := by
  apply ((ha.shows b.valid v (j*r)).tendsto.div_const (r*b.s)).congr'
  filter_upwards [v.wide (j*r)] with i le
  have eq : v.width i * (j*r) = j * d.t i := by rw [← e]; ring
  have hw : j * d.t i ≤ v.W i := eq ▸ le
  rw [Lease.parcelRaw_eq _ _ _ _ _ _ eq hw, pool_bid, Sb.rk_eq,
    Length.sb_push_monic _ (monic_up _ hw), ← Sb.rk_eq, div_div, price]
  congr 1
  dsimp [Capsule.sound, Sound.scale, scale, basis]
  rw [← e]
  ring

private lemma lub {j} (h : b.lease.HasBox b.valid v r j) :
    IsLUB (b.account d j) (rk (b.lease.box b.valid v r j) / (r*b.s)) := by
  have iff (a : LotList X) :
      Allowed Z d a ↔ a.In U (b.lease.field v r) := by simp [Allowed,LotList.In,Lease.field, lease,e]
  have le := Capsule.covers_parcel_iff.mp h.covers
  have pos := mul_pos hr b.pos
  constructor
  · rintro _ ⟨a,ha,aff,t⟩
    rw [tendsto_nhds_unique t (limit b d v e aff j)]
    exact div_le_div_of_nonneg_right (rk_mono (le a aff ((iff a).mp ha))) pos.le
  · intro x hx
    rw [div_le_iff₀ pos]
    by_contra! gt
    obtain ⟨a,aff,ha,g⟩ := Capsule.approx_parcel h _ (sub_pos.mpr gt)
    have := (div_le_iff₀ pos).mp (hx ⟨a, (iff a).mpr ha, aff, limit b d v e aff j⟩)
    rw [gap, inf_eq_right.mpr (le a aff ha)] at g
    linarith only [g,this]

end

variable {b : Auction C U Z} {w : ℝ}

omit [Serre.Available] [U.CI] in
lemma cont (b : Auction C U Z) : ContinuousOn b.lease.r (Set.Ico 0 w) :=
  (continuous_const.mul Z.cont).continuousOn

omit [Serre.Available] [U.CI] in
lemma mono (b : Auction C U Z) : MonotoneOn b.lease.r (Set.Ico 0 w) :=
  fun _ hx _ hy le => mul_le_mul_of_nonneg_left (Z.mono hx.1 hy.1 le) b.pos.le

lemma clears
    (p : ∀ v : Viewport U, v.Macro →
      ∀ j ∈ Set.Ioo 0 w, b.lease.Paid b.valid v 1 j)
    (wit : ∀ j ∈ Set.Ioo 0 w, ∃ J, b.lease.job.JetCert U j J) :
    b.Clears w where
  price hj d := by
    let v := Viewport.ofWidth U d.t d.pos
    have k := p v d.macro' _ hj
    have h := lub b d v one_pos (fun i => (mul_one _)) k.has
    rw [k.len] at h
    simpa only [lease, intervalIntegral.integral_const_mul, one_mul,
      mul_div_cancel_left₀ _ b.pos.ne'] using h
  winners hj := (wit _ hj).imp fun _ => (wins_iff _ _ _).mpr

omit [Serre.Available] [U.CI] in
lemma Clears.witness (h : b.Clears w) {j} (hj : j ∈ Set.Ioo 0 w) :
    ∃ J, b.lease.job.JetCert U j J :=
  (h.winners hj).imp fun _ => (wins_iff _ _ _).mp

lemma Clears.paid (h : b.Clears w) (v : Viewport U) (hv : v.Macro)
    {r} (hr : 0 < r) {j} (hj : j ∈ Set.Ioo 0 w) : b.lease.Paid b.valid v r j := by
  obtain ⟨_, k⟩ := h.witness hj
  have has := Lease.hasBox b.valid hv hr k
  refine ⟨has,?_⟩
  let d : Depth U :=
    { t := fun i => v.width i * r
      pos := fun i => mul_pos (v.width_pos i) hr
      macro' := by
        obtain ⟨m,pos,t⟩ := hv
        exact ⟨_,mul_pos pos hr,t.mono fun _ l => mul_le_mul_of_nonneg_right l hr.le⟩ }
  have eq := (lub b d v hr (fun _ => rfl) has).unique (h.price hj d)
  rw [div_eq_iff (mul_pos hr b.pos).ne'] at eq
  rw [eq, lease, intervalIntegral.integral_const_mul]; ring

lemma Clears.full (h : b.Clears w) {j} (hj : j ∈ Set.Ioo 0 w) : b.lease.job.Full U j :=
  Lease.full b.cont b.mono (fun v hv _ => h.paid v hv one_pos) hj

def Close (b : Auction C U Z) (J K : b.Jet) : Prop :=
  Tendsto (fun i => rdist (J i) (K i) / b.basis i) U.f (𝓝 0)

variable {j : ℝ} {J K : b.Jet}

lemma Wins.near (h : b.Wins J j) (k : b.Holds K j)
    (c : b.Clears w) (hj : j ∈ Set.Ioo 0 w) :
    Tendsto (fun i => gap (J i) (K i) / b.basis i) U.f (𝓝 0) := by
  have a := (wins_iff _ _ _).mp h
  have d : b.lease.job.Deep U j K := by
    intro R hR ε he
    filter_upwards [k.captures 1 one_pos R hR ε he] with i hi
    simpa using (eventually_ge_atTop (1:ℝ)).mono (fun x hx => hi x hx)
  have n := a.deep.near d (c.full hj) (a.small (b.lease.positive U))
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun i =>
    l.trans_le (div_nonneg (gap_nonneg ..) (b.basis_pos i).le), ?_⟩
  intro ε he
  filter_upwards [n _ (mul_pos (half_pos he) b.pos)] with i hi
  exact ((div_le_iff₀ (b.basis_pos i)).mpr (by rwa [zero_add,mul_assoc] at hi)).trans_lt
    (half_lt_self he)

lemma Wins.close (h : b.Wins J j) (k : b.Wins K j)
    (c : b.Clears w) (hj : j ∈ Set.Ioo 0 w) : b.Close J K := by
  simpa only [Close, rdist, add_div, add_zero] using
    (h.near k.2 c hj).add (k.near h.2 c hj)

section
omit [Serre.Available] [U.CI]

omit [GenericKit] in
lemma same_limit {x y z : I → ℝ} {r : ℝ}
    (t : Tendsto z U.f (𝓝 0)) (le : ∀ᶠ i in U.f, |x i - y i| ≤ z i) :
    Tendsto x U.f (𝓝 r) ↔ Tendsto y U.f (𝓝 r) := by
  have l : Tendsto (fun i => x i - y i) U.f (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using t.neg) t
      (le.mono fun _ h => (abs_le.mp h).1) (le.mono fun _ h => (abs_le.mp h).2)
  exact ⟨fun h => by simpa using h.sub l, fun h => by simpa using l.add h⟩

lemma Wins.replace (h : b.Wins J j) (hj : 0 < j) (e : b.Close J K) :
    b.Wins K j := by
  constructor
  · exact (same_limit e (.of_forall fun i => by
      rw [← sub_div, abs_div, abs_of_pos (b.basis_pos i)]
      exact div_le_div_of_nonneg_right (abs_rk_sub_le_rdist ..) (b.basis_pos i).le)).mp h.1
  · apply holds
    rw [← zero_add (0:ℝ)]
    apply h.2.captures.transfer _ hj
    intro ε he
    filter_upwards [Tendsto.eventually e (gt_mem_nhds (div_pos he b.pos))] with i hi
    have z := (div_le_iff₀ (b.basis_pos i)).mp hi.le
    rw [basis, ← mul_assoc, div_mul_cancel₀ ε b.pos.ne'] at z
    rw [zero_add]
    exact (gap_le_rdist ..).trans z

end

end OAI.NumberTheory.Langlands.LatticeModifications.Mid.Auction
