module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Title
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Full recession from continuous displacement

Exact price for displacement envelopes at every depth implies
the weaker `PointJob.Full`: asymptotic high efficiency on a deep
finite-array prefix. In particular it suffices that the efficiencies
are achieved in the limit as viewport is made long.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Topology
open scoped Ac

/-- Uniformizing a counting bound obtained using displacement envelopes. -/
lemma Viewport.uniform {I : Type} {U : UFrame I} [U.CI]
    (P : I → ℝ → ℝ → Prop) (mon : ∀ i x, Monotone (P i x)) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ v : Viewport U, (∀ i, δ ≤ v.width i) →
      ∃ B, ∀ᶠ i in U.f, P i (v.width i) B) :
    ∃ B > 0, ∀ᶠ i in U.f, ∀ x ≥ δ, P i x B := by
  by_contra bad
  have neg n : ∀ᶠ i in U.f, ¬∀ x ≥ δ, P i x ((n:ℕ)+1) :=
    Ultrafilter.eventually_not.mpr fun yes => bad ⟨_,by positivity,yes⟩
  have : Nonempty (Set.Ici δ) := ⟨δ,le_refl δ⟩
  obtain ⟨x,hx⟩ := U.saturation_nat (P := fun i n (x : Set.Ici δ) => ¬P i x n) fun n => by
    filter_upwards [neg n] with i hi
    push Not at hi
    obtain ⟨x,hx,a⟩ := hi
    exact ⟨⟨x,hx⟩,fun k hk yes => a (mon i x (by exact_mod_cast (show k ≤ n+1 by omega)) yes)⟩
  obtain ⟨B,hB⟩ := h (.ofWidth U (fun i => x i) (fun i => hd.trans_le (x i).2)) fun i => (x i).2
  obtain ⟨n,hn⟩ := exists_nat_gt B
  obtain ⟨i,hi,k⟩ := (hB.and (hx n)).exists
  exact k (mon i _ hn.le hi)

lemma push_tau_ker {C : Ac} [Abel C] [Tau C] {X Y : C} {g : Mor X Y}
    (hg : g.Monic) (x : Sb X) (t : ℝ) :
    g.push x ⊓ (tau t Y).ker = g.push (x ⊓ (tau t X).ker) := by
  rw [← Mor.push_inf_pull, ← Mor.ker_seq, ← tau_nat, Mor.ker_seq, hg.ker, Mor.pull_bot]
variable {I : Type} [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type}

namespace Lease

open CategoryTheory.Langlands

variable {U : UFrame I} {c : Capsule C sites} {hc : c.Valid U}
  {L : Lease c} {v : Viewport U} {d j : ℝ} {f : LotList sites}
  {Y : ∀ i, Sb (gen _ (c.bundle i))}

variable [Serre.Available.{0}] [U.CI]

/-- Recession from a clip lower estimate. -/
lemma full_of_clip (h :
    ∀ ε > 0, ∃ b > 0, b ≤ j ∧ ∀ v : Viewport U, v.Macro →
      L.HasBox hc v 1 j ∧
      (L.r j - ε)*b < clip (L.box hc v 1 j) ⊥ b) :
    L.job.Full U j := by
  intro ε he
  obtain ⟨b,hb,hbj,h⟩ := h ε he
  let P i x B := ∃ s, L.job.Offers i x B s ∧
      (L.r j - ε) * c.unit i * b * x ≤
        rk (PointJob.bid (j*x) s ⊓ (tau (b*x) _).ker)
  have mon i x : Monotone (P i x) :=
    fun _ _ le ⟨s, ⟨m,bd⟩,k⟩ => ⟨s, ⟨m,bd.trans (mul_le_mul_of_nonneg_right le (c.unit_pos i).le)⟩,k⟩
  suffices ∃ B > 0, ∀ᶠ i in U.f, ∀ x ≥ 1, P i x B by
    obtain ⟨B,hB,q⟩ := this
    exact ⟨b,hb,hbj,B,hB,q.mono fun _ g => eventually_atTop.mpr ⟨1,g⟩⟩
  apply Viewport.uniform P mon one_pos
  intro v hv
  obtain ⟨has,pr⟩ := h v ⟨1,one_pos,.of_forall hv⟩
  obtain ⟨f,hf,a,near⟩ := Capsule.approx_parcel has _ (sub_pos.mpr pr)
  have high : (L.r j - ε)*b < rk ((c.parcel v f (j*1)).film b) := by
    rw [Snapshot.rk_film]
    have k := (clip_triangle _ _ ⊥ b).trans_lt (add_lt_add_left ((clip_le ..).trans_lt near) _)
    linarith only [k]
  obtain ⟨B,-,ba⟩ := offers_pool hf a
  have p := ((hf.shows hc v (j*1)).film b).tendsto.eventually (le_mem_nhds high)
  use B
  filter_upwards [ba,p,v.wide (j*1)] with i ofr bd wide
  rw [mul_one] at ofr
  refine ⟨_,ofr,?_⟩
  have e : v.width i * (j*1) = j*v.width i := by ring
  rw [e] at wide
  rw [le_div_iff₀ ((c.sound v).scale_pos i), Pi.inf_apply,
    parcelRaw_eq _ _ _ _ _ _ e wide, push_tau_ker (monic_up ..)] at bd
  rw [mul_comm b]
  have bd' := bd.trans ((len _).sb_push_le _ _)
  refine le_trans ?_ bd'
  change _ ≤ _ * (v.width i * c.unit i)
  exact le_of_eq (by ring)

open intervalIntegral Set

variable {a : ℝ}

omit [U.CI] in
lemma Paid.secant (q : L.Paid hc v d j) {x} (p : L.Paid hc v d x) (hd : 0 < d)
    (cts : ContinuousOn L.r (Ico 0 a)) (mon : MonotoneOn L.r (Ico 0 a))
    (hx : 0 ≤ x) (le : x ≤ j) (hj : j < a) :
    (j-x)*d * L.r x ≤ clip (L.box hc v d j) ⊥ ((j-x)*d) := by
  simp only [clip, q.has.lower_box (mul_nonneg (sub_nonneg.mpr le) hd.le), gap,
    inf_bot_eq, Snapshot.rk_bot, sub_zero, q.len, p.len]
  have int {x y : ℝ} (hx : 0 ≤ x) (le : x ≤ y) (hy : y < a) :
      IntervalIntegrable L.r MeasureTheory.volume x y :=
    ContinuousOn.intervalIntegrable (cts.mono (by
      rw [uIcc_of_le le]
      exact fun _ h => ⟨hx.trans h.1,h.2.trans_lt hy⟩))
  rw [← mul_sub, ← integral_add_adjacent_intervals (int le_rfl hx (le.trans_lt hj))
    (int hx le hj), add_sub_cancel_left]
  rw [mul_comm _ d, mul_assoc, ← smul_eq_mul (j-x), ← integral_const]
  exact mul_le_mul_of_nonneg_left (integral_mono_on le intervalIntegrable_const (int hx le hj)
    fun _ h => mon ⟨hx,le.trans_lt hj⟩ ⟨hx.trans h.1,h.2.trans_lt hj⟩ h.1) hd.le

lemma full (cts : ContinuousOn L.r (Ico 0 a)) (mon : MonotoneOn L.r (Ico 0 a))
    (p : ∀ v : Viewport U, v.Macro → ∀ x ∈ Ioo 0 a, L.Paid hc v 1 x) (hj : j ∈ Ioo 0 a) :
    L.job.Full U j := by
  apply full_of_clip (hc := hc)
  intro ε he
  have cra : ContinuousAt L.r j :=
    cts.continuousAt (Ico_mem_nhds hj.1 hj.2)
  obtain ⟨x,hx,hj',hr⟩ := ((eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds ((eventually_mem_set.mpr (Ioo_mem_nhds hj.1 hj.2)).and
      (cra.eventually (lt_mem_nhds (sub_lt_self _ he)))))) :
      ∀ᶠ x in 𝓝[<] j, x ∈ Iio j ∧ x ∈ Ioo 0 a ∧ L.r j - ε < L.r x).exists
  have b := sub_pos.mpr (show x < j from hx)
  refine ⟨_, b, sub_le_self _ hj'.1.le, fun v hv => ⟨(p v hv j hj).has, ?_⟩⟩
  have h := (p v hv j hj).secant (p v hv x hj') one_pos cts mon hj'.1.le
    (show x < j from hx).le hj.2
  rw [mul_one] at h
  rw [mul_comm]
  exact (mul_lt_mul_of_pos_left hr b).trans_le h

lemma Settled.full (s : L.Settled hc a) (hj : j ∈ Ioo 0 a) :
    L.job.Full U j :=
  Lease.full s.continuous s.mono (fun v hv _ => s.paid v hv one_pos) hj
