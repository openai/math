module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Cleared
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Box
import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.JetLogic
import OAI.NumberTheory.Langlands.LatticeModifications.Maximal

/-!
# Prefix delivery

A fully paid lease delivers straight prefixes of the jets. Thus
the unary grid conditions for contact-box peeling hold.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Topology
open scoped Ac

variable {I : Type} [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type}

namespace Lease

variable {U : UFrame I} {c : Capsule C sites} {hc : c.Valid U}
  {L : Lease c} {v : Viewport U} {d j : ℝ} {f : LotList sites}
  {Y : ∀ i, Sb (gen _ (c.bundle i))}

open Set

variable {a x y : ℝ} {Z : ∀ i, Sb (gen _ (c.bundle i))}
  [Serre.Available.{0}] [U.CI]

namespace Cleared

variable (s : L.Cleared hc a)

include s in
lemma gap_limit (hx : x ∈ Ioo 0 a) (le : x ≤ y)
    (p : L.job.JetCert U x Y) (q : L.job.JetCert U y Z) :
    Tendsto (fun i => gap (Y i) (Z i) / c.unit i) U.f (𝓝 0) := by
  have h := p.near q le (L.positive U) (s.full hx)
  refine tendsto_order.mpr ⟨fun _ hb => .of_forall fun i =>
    hb.trans_le (div_nonneg (gap_nonneg ..) (c.unit_pos i).le), ?_⟩
  intro b hb
  filter_upwards [h _ (half_pos hb)] with i hi
  rw [zero_add] at hi
  exact ((div_le_iff₀ (c.unit_pos i)).mpr hi).trans_lt (half_lt_self hb)

include s in
lemma tube_mono (v : Viewport U) (hx : x ∈ Ioo 0 a) (le : x ≤ y)
    (p : L.job.JetCert U x Y) (q : L.job.JetCert U y Z) (t : ℝ) :
    (c.sound v).tube v.W Y t ≤ (c.sound v).tube v.W Z t :=
  (show (c.sound v).Rate Y (L.r x) from p.rank).mono
    (s := L.r y) q.rank (v.wide t) (s.gap_limit hx le p q)

omit [GenericKit] [Serre.Available] in
private lemma clip_change {α : Type*} [Lattice α] [Ranked α] [Lowers α] [OrderBot α]
    (k b : α) (t : ℝ) :
    gap k b - gap (lower t k) (lower t b) =
      clip (k ⊔ b) ⊥ t - clip b ⊥ t := by
  simp only [clip, lower_sup, gap_eq, sup_bot_eq]
  ring

include s in
lemma deliver (hv : v.Macro) (hd : 0 < d) (hj : j < a) (hx : 0 < x)
    (le : x ≤ j) (p : L.job.JetCert U x Y) :
    (c.sound v).tube v.W Y ((j-x)*d) ≤ L.box hc v d j := by
  have px : (c.sound v).Rate Y (L.r x) := p.rank
  let f y := gap ((c.sound v).tube v.W Y ((y-x)*d)) (L.box hc v d y)
  suffices f j ≤ f x by
    apply gap_nonpos.mp
    refine this.trans (gap_nonpos.mpr ?_)
    rw [px.tube_nonpos v.W (by simp)]
    exact bot_le
  apply diff_nonpos_of_diff_mul (r := fun z => d * L.r z) le
  intro y z e g h
  have hy := hx.trans_le e
  have ha := h.trans_lt hj
  have hz : z ∈ Ioo 0 a := ⟨hy.trans_le g,ha⟩
  have py := s.paid v hv hd ⟨hy,g.trans_lt ha⟩
  have pz := s.paid v hv hd hz
  obtain ⟨T,q⟩ := s.witness hz
  have rz : (c.sound v).Rate T (L.r z) := q.rank
  have cap : (c.sound v).tube v.W Y ((z-x)*d) ≤ (c.sound v).tube v.W T (z*d) :=
    (s.tube_mono v ⟨hx,le.trans_lt hj⟩ (e.trans g) p q _).trans
      (rz.height (v.wide _) (mul_le_mul_of_nonneg_right (sub_le_self _ hx.le) hd.le))
  have ht := mul_nonneg (sub_nonneg.mpr g) hd.le
  unfold f
  rw [← pz.has.lower_box ht, show (y-x)*d = (z-x)*d - (z-y)*d by ring,
    ← px.lower_tube (v.wide _) ht, clip_change]
  refine (sub_le_sub (clip_mono_left (sup_le cap (pz.has.bound hv hd q)) _ _)
    (pz.secant py hd s.continuous s.mono hy.le g ha)).trans ?_
  simp only [clip, gap, inf_bot_eq, Snapshot.rk_bot, sub_zero]
  rw [rz.lower_tube (v.wide _) ht, rz.length (v.wide _), rz.length (v.wide _),
      show z*d - (z-y)*d = y*d by ring, max_eq_left (mul_pos hz.1 hd).le,
      max_eq_left (mul_pos hy hd).le]
  exact le_of_eq (by ring)

include s in
lemma grid (hv : v.Macro) (hd : 0 < d) (hj : j ∈ Ioo 0 a)
    {K : ℝ → ∀ i, Sb (gen _ (c.bundle i))}
    (p : ∀ x ∈ Ioc 0 j, L.job.JetCert U x (K x)) :
    Anchor.Grid (L.box hc v d j) (fun x => (c.sound v).tube v.W (K x) (j*d)) j d := by
  have sub : Ioc 0 j ⊆ Ioo 0 a := fun _ hx => ⟨hx.1,hx.2.trans_lt hj.2⟩
  have r x hx : (c.sound v).Rate (K x) (L.r x) := (p x hx).rank
  refine ⟨hj.1,hd,fun x hx _ hy le => s.tube_mono v (sub hx) le (p x hx) (p _ hy) _, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨L.r x, fun t ht => ?_⟩
    rw [(r x hx).lower_tube (v.wide _) ht, gap, inf_bot_eq, Snapshot.rk_bot, sub_zero,
      (r x hx).length (v.wide _)]
  · intro x hx
    have ht := mul_nonneg (sub_nonneg.mpr hx.2) hd.le
    rw [(s.paid v hv hd hj).has.lower_box ht, (r x hx).lower_tube (v.wide _) ht,
      show j*d - (j-x)*d = x*d by ring]
    exact (s.paid v hv hd (sub hx)).has.bound hv hd (p x hx)
  · intro x hx
    rw [(r x hx).lower_tube (v.wide _) (mul_pos hx.1 hd).le, ← sub_mul]
    exact s.deliver hv hd hj.2 hx.1 hx.2 (p x hx)

end Cleared

namespace Settled

variable (s : L.Settled hc a)

include s in
lemma gap_limit (hx : x ∈ Ioo 0 a) (le : x ≤ y)
    (p : L.job.JetCert U x Y) (q : L.job.JetCert U y Z) :
    Tendsto (fun i => gap (Y i) (Z i) / c.unit i) U.f (𝓝 0) :=
  s.cleared.gap_limit hx le p q

include s in
lemma tube_mono (v : Viewport U) (hx : x ∈ Ioo 0 a) (le : x ≤ y)
    (p : L.job.JetCert U x Y) (q : L.job.JetCert U y Z) (t : ℝ) :
    (c.sound v).tube v.W Y t ≤ (c.sound v).tube v.W Z t :=
  s.cleared.tube_mono v hx le p q t

include s in
lemma deliver (hv : v.Macro) (hd : 0 < d) (hj : j < a) (hx : 0 < x)
    (le : x ≤ j) (p : L.job.JetCert U x Y) :
    (c.sound v).tube v.W Y ((j-x)*d) ≤ L.box hc v d j :=
  s.cleared.deliver hv hd hj hx le p

include s in
lemma grid (hv : v.Macro) (hd : 0 < d) (hj : j ∈ Ioo 0 a)
    {K : ℝ → ∀ i, Sb (gen _ (c.bundle i))}
    (p : ∀ x ∈ Ioc 0 j, L.job.JetCert U x (K x)) :
    Anchor.Grid (L.box hc v d j) (fun x => (c.sound v).tube v.W (K x) (j*d)) j d :=
  s.cleared.grid hv hd hj p

end Settled
end Lease
end OAI.NumberTheory.Langlands.LatticeModifications
