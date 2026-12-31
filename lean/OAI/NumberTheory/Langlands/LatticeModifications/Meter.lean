module

public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Ballad

/-!
# Dilation of point bills

Horizontal single-claim lead scaling. Weight multiplies by c; the requested
aperture multiplies by c; the depth divides by c. In that depth coordinate
the job itself is unchanged. The daylight condition is homogeneous.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter Supply _root_.Topology Terrain

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

private theorem Arrangement.boxSpeed_scale
    {n} {E L : Type} [Nonempty L] (a : Arrangement n E L) (p c : ℝ) (w) (i) :
    a.boxSpeed p (fun i => c * w i) i = c * a.boxSpeed p w i := by
  rcases i with i|i
  · cases i using Fin.cases with
    | succ i => rfl
    | zero =>
      unfold boxSpeed
      rw [Profile.boxWeight_zero, Profile.boxWeight_zero]
      generalize h : Fin.last _ = j
      cases j using Fin.cases with
      | zero =>
        have i : a.profile.Leg := a.legEquiv.symm (Classical.arbitrary L)
        exact (Nat.ne_of_gt (Fin.pos i) (congrArg Fin.val h)).elim
      | succ j =>
        rw [Fin.cases_succ, Fin.cases_succ]
        exact mul_left_comm ..
  · rfl

private lemma clock_scale {L} {s : ClockData L} {p l w}
    (h : s.Native p l w) {c : ℝ} (pos : 0 < c) :
    s.Native p l (fun i => c * w i) where
  pos i := mul_pos pos (h.pos i)
  pairwise := h.pairwise.imp (fun e => mul_lt_mul_of_pos_left e pos)
  ratio i j := (mul_lt_mul_of_pos_left (h.ratio i j) pos).trans_eq (mul_left_comm ..)


variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {j : ℕ} {v : I → Venue l y} {c : ℝ}

abbrev Blot.meter (b : Blot S) (c : ℝ) : Blot S :=
  { b with w := fun i => c * b.w i }

abbrev Fleck.meter (f : Fleck v j) (c : ℝ) : Fleck v j :=
  { f with blot := f.blot.meter c }

private lemma Fleck.meter_spot [Nonempty S.Leg] (f : Fleck v j) (i t) (h : 0 < c) :
    (f.meter c).zone i (t / c) = f.zone i t := by
  simp only [zone, Blot.spot, Blot.meter,
    FieldSetup.Scope.Quake.Contact, Tags.String.Contact, Arrangement.boxSpeed_scale]
  have h' (x : ℝ) : c * x * (t / c) = x * t := by
    field_simp
  simp only [h']
  rfl

lemma Blot.meter_jac (b : Blot S) (c : ℝ) :
    (b.meter c).jac = c ^ S.clock.totalDim * b.jac := by
  simp [jac, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ClockData.totalDim]

lemma Blot.meter_rent (b : Blot S) (h : 0 < c) (t : ℝ) :
    (b.meter c).rent (c*t) = b.rent t := by
  simp only [rent, meter_jac, mul_pow, show (b.meter c).area = b.area from rfl]
  field_simp


namespace Station

variable (r : Station I l y) (A : Badges) (f : Fleck r.v j)
  [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  (cap : Capsule C (r.poses A)) (U : UFrame I) (u : ℝ)

lemma meter_strong [Nonempty S.Leg] (hc : 0 < c)
    {K} (h : (r.lease A (f.meter c) cap).job.Strong U (c*u) K) :
    (r.lease A f cap).job.Strong U u K := by
  intro ε hε
  filter_upwards [h (ε*c) (mul_pos hε hc)] with i hi
  have t : Tendsto (fun x : ℝ => x / c) atTop atTop :=
    tendsto_id.atTop_div_const hc
  filter_upwards [t.eventually hi] with x hx
  have box : (r.lease A (f.meter c) cap).job.box i (x/c) =
      (r.lease A f cap).job.box i x := by
    simp only [Lease.job, lease, spot, Fleck.Zone, f.meter_spot _ _ hc]
  rw [box, show c*u*(x/c) = u*x by field_simp] at hx
  intro s hs
  refine (hx s hs).trans_eq ?_
  change ε*c*cap.mass i*(x/c) = ε*cap.mass i*x
  field_simp

lemma meter_small (hc : 0 < c)
    {K η} (h : (r.lease A (f.meter c) cap).job.Small U (c*u) K η) :
    (r.lease A f cap).job.Small U u K η := by
  simpa only [PointJob.Small, Lease.job, lease, f.blot.meter_rent hc] using h

end Station


lemma Daylight.Morn.meter {D : Daylight S} {U : UFrame I} {T : I → Terrain l y}
    {f : Fleck (fun i => (T i).venue) j} {t z A a}
    (h : D.Morn U T t z A f a) (hc : 0 < c) :
    D.Morn U T t z A (f.meter c) (c*a) :=
  { h with
    native := clock_scale h.native hc
    lets := by
      obtain ⟨x, K, R, light, compact, colors, pos, ge, le⟩ := h.lets
      refine ⟨x, K, c*R, ⟨light.reads, light.near⟩, compact, colors, mul_pos hc pos,
        (fun i => mul_le_mul_of_nonneg_left (ge i) hc.le), ?_⟩
      refine (mul_le_mul_of_nonneg_left le hc.le).trans_eq ?_
      unfold Daylight.aperture
      ring }

namespace Notary.Claim

variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop} {T : I → WireSys B.N}
  (p : Claim S T) {U : UFrame I}

abbrev meter (c : ℝ) : Claim S T :=
  {p with fleck := p.fleck.meter c, u := c*p.u}

omit [VelocityKit] in
lemma glow_meter {D z A}
    (h : p.Glow D U z A) (hc : 0 < c) :
    (p.meter c).Glow D U z A :=
  {h with
    dawn := by
      obtain ⟨a,ha,p0,p1⟩ := h.dawn
      exact ⟨_, ha.meter hc, mul_pos hc p0, mul_lt_mul_of_pos_left p1 hc⟩}

lemma strong_meter [Nonempty S.Leg] {z A x} (hc : 0 < c)
    (h : ((p.meter c).session z A).strong U x) : (p.session z A).strong U x :=
  let st := land p.run.site p.limit (p.run.zoom z)
  let cap := Terrain.cap p.o p.run.site p.limit (p.run.zoom z) A
  st.meter_strong A p.fleck cap (p.run.during U) p.u hc (K := p.run.lifted x) h

lemma leads_meter [Nonempty S.Leg] {z A} (q : Claim S T) (hc : 0 < c)
    (h : (p.meter c).Leads U z A (q.meter c)) : p.Leads U z A q := by
  intro η hη
  obtain ⟨x,strong,small,strong'⟩ := h _ hη
  let st := land p.run.site p.limit (p.run.zoom z)
  let cap := Terrain.cap p.o p.run.site p.limit (p.run.zoom z) A
  refine ⟨x, p.strong_meter (x := x) hc strong, ?_, q.strong_meter (x := x) hc strong'⟩
  exact st.meter_small A p.fleck cap (p.run.during U) p.u hc (η := η) (K := p.run.lifted x) small

end Notary.Claim

namespace Notary

variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop} {D : Daylight S}

lemma Claim.Soloist.meter {T : I → WireSys B.N} {p : Claim S T} {U A b f}
    {t : Tuner} {φ : ∀ i, Broadcast S B (T i) f t} (h : p.Soloist U A b f φ c) :
    (p.meter c).Soloist U A b f φ 1 :=
  ⟨h.shaft, h.slot, fun i => by rw [one_mul]; exact h.hub i, h.climate, h.beat⟩

lemma DuetLaw.scale {good : ∀ o : Outpost B, S.Scope o.p → Prop}
    (h : DuetLaw D good 1) (hc : 0 < c) : DuetLaw D good c := by
  intro I U T _ _ z A b f t φ p q hp hq duet
  rcases isEmpty_or_nonempty S.Leg with empty | ne
  · exact h (b := b) (φ := φ) hp hq {duet with
      first := {duet.first with hub := isEmptyElim}
      second := {duet.second with hub := isEmptyElim} }
  apply p.leads_meter q hc
  refine h (b := b) (φ := φ) (p := p.meter c) (q := q.meter c) hp hq ?_
  refine ⟨p.glow_meter duet.fst hc, q.glow_meter duet.snd hc, duet.first.meter,
    duet.second.meter, ?_, duet.mask, congrArg (c * ·) duet.yaw, duet.shares⟩
  intro i
  change c * p.fleck.blot.w i / S.clock.speed (p.limit.colors b) i =
    c * q.fleck.blot.w i / S.clock.speed (q.limit.colors b) i
  rw [mul_div_assoc, mul_div_assoc]
  exact congrArg (c * ·) (duet.spans i)

end Notary
end OAI.NumberTheory.Langlands.LatticeModifications
