module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Strip

/-!
# Corrected sector: allowed cut

We have one pilot for the peak (fixed early), another for a deep
slot. Intersect slot pilot with a peeled peak pilot, and add delayed
lane. Outer cost to this `allow` cut is small in sum. Compute an
upper bound in the trial satellite via paid approximation; this is
where we switch markers.
-/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology

variable {I : Type} {d : Desk I}

set_option linter.unusedSectionVars false

namespace Strip

variable {Z M : Type} [GeneralizedBooleanAlgebra M] {g : Country Z M} {l : LiftSeed Z M d}
variable [Rich l.V] [Rich l.Y] [Rich l.Ym]
variable {e : Play g l} (r : Strip e)

include e in
theorem hit_mono {c c' : M} (h : c ≤ c') (t j) :
    g.hit c t j → g.hit c' t j := by
  intro p
  rw [←sup_eq_right.mpr h]
  exact (e.sun.hit_sup ..).mpr (.inl p)

theorem outward (i : r.R.I) {c} (h : c ≤ r.Ω) :
    g.flag r.R.q c r.R.L r.R.D ≤ Tariff.toll (r.R.bid i) (cover_fee r.R i) := by
  refine le_trans ?_ (r.shine.outward i)
  intro j
  unfold Country.flag Country.mark badge
  apply add_le_add le_rfl
  split
  · rename_i k; rw [ite_eq_left (hit_mono (e := e) h _ _ k)]
  · split
    · exact (mul_pos r.Lp r.shine.D_pos).le
    · exact le_rfl

theorem cover (i) : Fair (cover_fee r.R i) :=
  fair_well (r.shine.outer i) r.Lp.le

theorem safe (i) : l.safe (cover_fee r.R i) :=
  e.valid.safe (r.cover i) ⟨_,(r.shine.outer i).earns _ ⟨r.Lp.le,le_rfl⟩⟩

theorem bid (i) : Fair (r.R.bid i) := fair_bid r.shine i

def err : (l.V*l.Y).Cut :=
  (l.V*l.Y).delay r.w (l.V.rect l.Y (l.inc.pay r.R.q) (l.sat.pay 0))

theorem err_paid :
    PaidBy l (post _ r.err) (lag r.w (buy l.trial (first r.R.q))) := by
  have h := PaidBy.exact (l := l) (.delay r.w (.rectangle r.R.q 0))
    (by rw [Tariff.Test.Fits,Tariff.Test.Fits]; exact ⟨r.wp.le,r.q,fair_zero,.inl rfl⟩)
  have same : first r.R.q = Tariff.toll r.R.q 0 := funext fun _ => (add_zero _).symm
  rw [same, bought_toll e.valid.rectangle r.q fair_zero]
  rw [Tariff.Test.eval,Tariff.Test.eval,Tariff.Test.eval,Tariff.Test.eval] at h
  exact h

variable (P : M → (l.V*l.Y).Cut) (N : ℝ)
variable (S : M → (l.V*l.Y).Cut)

def allow (c : M) :=
  (S c ⊓ (l.V*l.Y).peel r.A (P c)) ⊔ r.err

def deepFee (c : M) := g.flag r.R.q c r.lo N

def Fine : Prop :=
  ∀ c, ∃ s, Pilot l s (r.deepFee N c) (S c) ∧
    e.r.Detects s r.R.h (g.flag r.R.fee c r.lo N)

theorem fine :
    ∀ᶠ N in e.depths, ∃ S, r.Fine N S := by
  have h := e.ready.deep.choose_spec.2.2 _ _ _
    r.h r.shine.h_paid r.admits r.low r.lo_a
  filter_upwards [h,e.deep (eventually_ge_atTop 0)] with N hn np
  choose s ad back det using hn
  choose Q k using fun c => pilot e.valid (ad c) (fair_flag g r.q c r.low.le np) (back c)
  exact ⟨Q,fun c => ⟨s c,k c,det c⟩⟩

variable {N P S}

/-- Deep trial flag pays peeled peak. -/
theorem crest (n : r.Enough N) (c) :
    buy l.trial (r.deepFee N c) ≤ lift r.A (buy l.trial (g.mark c l.a l.T)) := by
  rw [←lag_gc]
  have h := (post_le _).mpr
    (e.valid.falls r.admits c r.low r.lo_a.le e.valid.T_pos n.T)
  apply (lag_le h).trans
  have f := fair_flag g r.q c r.low.le e.valid.T_pos.le
  rw [Tariff.flag,post_buy,←dearer e.valid.trial f r.Ap.le]
  refine dear e.valid.trial (fair_mark g c e.valid.a_pos.le e.valid.T_pos.le)
    (fair_plus f r.Ap.le) (fun j => ?_)
  unfold plus Country.flag Country.mark badge
  have q : 0 ≤ r.R.q j.1 := r.q.nonneg _
  split
  · unfold A; linarith only [q]
  · exact add_nonneg (add_nonneg q le_rfl) r.Ap.le

def offer (i : r.R.I) := box (buy l.inc (r.R.bid i)) (buy l.sat (cover_fee r.R i))

/-- The correction loss is bounded by a sweep loss. -/
theorem budget (hP : Cirquee g l P) (n : r.Enough N) (fine : r.Fine N S)
    (i) {c} (hc : c ≤ r.Ω) :
    toll (r.offer i) (post _ (r.allow P S c)) ≤
      toll (buy l.trial (g.flag r.R.q c r.R.L r.R.D))
        (buy l.trial (r.deepFee N c) ⊔
          lag ((r.R.L-r.lo)*r.R.D) (buy l.trial (first r.R.q))) := by
  obtain ⟨_,pil,_⟩ := fine c
  have h := (pil.paid.inf ((hP c).paid.peel r.Ap.le)).sup r.err_paid
  rw [inf_eq_left.mpr (r.crest n c)] at h
  apply (h.compare e.valid (r.bid i) (r.cover i) (.inr (r.safe i))).trans
  exact both
    (dear e.valid.trial (fair_flag g r.q c r.Lp.le r.shine.D_pos.le)
      (fair_toll (r.bid i) (r.cover i)) (r.outward i hc))
    (sup_le_sup le_rfl (lag_anti r.wp.le r.shine.w_high _))

theorem save (hP : Cirquee g l P) (n : r.Enough N) (fine : r.Fine N S)
    (i) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ π : Finpartition r.Ω in atBot,
      ∑ c ∈ π.parts, toll (r.offer i) (post _ (r.allow P S c)) ≤ d.bill δ :=
  (e.valid.sweeps r.admits r.low r.shine.L_in.1
    (r.shine.L_in.2.trans r.u_a).le r.shine.D_pos n.D _ _ hd).mono fun π h =>
      (Finset.sum_le_sum (fun _ hc => r.budget hP n fine i (π.le hc))).trans h

def target (i : r.R.I) := r.R.h + r.R.bump i + r.R.bid i
def source (i : r.R.I) := buy e.p (r.R.h + r.R.bump i)

variable (P S)

structure Permit (π : Finpartition r.Ω) (i : r.R.I) (ε : ℝ)
    (q : Sensor l.Y r.s) (Q : (l.V*q.D).Cut) : Prop where
  spots : q.Spots (buy l.sat (core_fee r.R r.u i)) r.R.b
  cost : Q ≤ l.V.frame q.D (l.inc.pay (r.R.bid i))
  trim (c) (hc : c ∈ π.parts) :
    (l.V*q.D).send _ (q.pulse.plug _) Q ≤ (l.V*l.Y).frame q.E (r.allow P S c)
  wins {F : Cord d} [Rich F] (hf : Tariff.Battery F) (B) :
    toll (post _ B) (wall F (r.source i)) ≤
      toll ((e.J F).burn q.D B Q) (wall q.D (wall F (buy e.t (r.target i)))) + d.bill ε

theorem pure_receiver (q : Sensor l.Y r.s) : Pure q.E := q.power.rank

variable {P S} [SemiRotorKit.{0,0}]

theorem permit (hP : Cirquee g l P) (n : r.Enough N) (fine : r.Fine N S)
    (i) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ π : Finpartition r.Ω in atBot, ∃ q Q, r.Permit P S π i ε q Q := by
  let cover := l.sat.pay (cover_fee r.R i)
  obtain ⟨q,hq⟩ := sensor r.sp cover
  have spots := Sensor.spots i hq e.valid.y r.shine r.low le_rfl
  obtain ⟨δ,hd,w⟩ := e.profitably (fair_add r.h (fair_bump r.shine i))
    (r.shine.picked i) (r.shine.bid i) he
  filter_upwards [r.save hP n fine i (mul_pos r.sp (half_pos hd))] with π hπ
  let B := l.inc.pay (r.R.bid i)
  let bill := l.V.frame q.D B
  let need := π.parts.inf (r.allow P S)
  let Q := bill ⊓ (q.lens _).back ((l.V*l.Y).frame q.E need)
  refine ⟨q,Q,spots,inf_le_left,fun c hc j => ?_,?_⟩
  · have land : ((q.lens _).f j).push (Q j) ≤ (l.V*l.Y).frame q.E need j :=
      Mor.push_le_iff.mpr inf_le_right
    apply land.trans
    have k : need ≤ r.allow P S c := Finset.inf_le hc
    exact (d.g j).rect_mono (k j) le_rfl
  intro F _ hf
  apply w q.power.battery hf Q inf_le_left
  have lands : (q.lens _).push (post _ bill) ≤ wall q.E (r.offer i) :=
    post_mono _ (q.raw_send B cover hq.fits)
  change toll (post _ bill)
    (post _ bill ⊓ (q.lens _).pre (wall q.E (post _ need))) < d.bill δ
  rw [via_inf]
  suffices r.s • toll (post _ bill) ((q.lens _).pre (wall q.E (post _ need))) < d.bill (r.s*δ) by
    by_contra! k
    rw [←Bud.smul_bill] at this
    exact this.not_ge (smul_le_smul_of_nonneg_left k r.sp.le)
  rw [←Reach.push_toll]
  apply lt_of_le_of_lt (lower_toll lands _)
  rw [(r.pure_receiver q).wall,post_many _ π.parts]
  exact lt_of_le_of_lt ((toll_many ..).trans hπ)
    (Bud.bill_lt.mpr (mul_lt_mul_of_pos_left (half_lt_self hd) r.sp))

end Strip

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
