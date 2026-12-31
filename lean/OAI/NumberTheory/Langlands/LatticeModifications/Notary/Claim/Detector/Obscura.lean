module

public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim.Raster
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalShoot
import OAI.Combinatorics.Langlands.GapSup

/-!
# Horizontal approvals for detector plays
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim

open Point Terrain _root_.Filter _root_.Topology Supply

variable {I F : Type} [Field F] [NumberField F]
  [GenericKit.{0}] [VelocityKit.{0}]
  {S : FieldSetup F} {B : Backdrop} {T : I → WireSys B.N}
  {p : Claim S T} {U : UFrame I} {z : I → Badge → ℕ} {A : Badges} {f : Face}

namespace Detector

open Combinatorics.Langlands

variable (R : p.Detector U z A f) (δ : p.run.Log → Offset S.n F)

omit [VelocityKit] in
lemma hull_slots : R.hull.slots = {p.j} := by rw [hull, R.D.hull_slots, R.face, R.slots]

omit [VelocityKit] in
lemma hull_sub : A ⊆ R.hull := R.w.sub.trans R.D.keep_sub

omit [VelocityKit] in
lemma hull_fast : ∃ b ∈ A, Fastest U z R.hull b := ⟨_,R.w.anchor,R.w.fast⟩

abbrev Films := ∀ i, B.Cuts S (T i) (R.hull.withZoom (z i))

/-- Mask transferred horizontally *after intersection*. The ordinary vertical
prize can be chosen freely. Transfer must cover the vertical cut up to
`o(sample)`; in the opposite direction we allow `θ unit` error.
-/
def Returned (θ : ℝ) :=
  ∃ x a, ∃ k : R.Films, R.Prize x ∧ R.Plays δ a ∧
    (∀ ε > (0:ℝ), ∀ᶠ j in (p.run.during U).f,
      gap (x j ⊓ R.mask a j) (p.run.lifted k j) ≤ ε * R.job.mass j) ∧
    R.job.Near (p.run.during U) (p.run.lifted k) (x ⊓ R.mask a) θ

/-- Joint mask transferred through the crossing relation; here before
intersection with ordinary horizontal cut. -/
def Joint :=
  ∃ a, R.Plays δ a ∧ ∃ k : R.Films, p.run.Takes U k (R.mask a)

/-- Conclusion. Definitionally a sensor on the detector hull, not requiring
point deletions yet. -/
abbrev Sensor (η) := ∃ k, R.session.strong U k ∧ R.session.small U k η

variable {R δ} {z₀ η : ℝ}

lemma Green.sensor {θ}
    (g : R.Green δ z₀ η) (r : R.Returned δ θ) : R.Sensor (η + θ) := by
  obtain ⟨x,a,k,hx,ha,cov,err⟩ := r
  obtain ⟨strong, small⟩ := g.expose hx ha
  refine ⟨k,strong.like g.pos cov,?_⟩
  change R.job.Small _ p.u (p.run.lifted k) _
  intro ε he
  filter_upwards [small _ (half_pos he), err _ (half_pos he)] with i hi e
  exact (sub_le_iff_le_add'.mp (sub_rk_le_gap _ _)).trans
    ((add_le_add hi e).trans_eq (by ring))

lemma Joint.returned
    (h : R.Joint δ) (live : p.run.Live U p.limit z R.hull)
    (won : ∃ x, R.Wins x) : R.Returned δ 0 := by
  obtain ⟨a,ha,k,hk⟩ := h
  obtain ⟨x,hx⟩ := won
  have rel := live.works.inf (live.works.takes x) hk
  have act := live.works.takes (x ⊓ k)
  refine ⟨_,_,x ⊓ k,hx,ha,
    fun ε he => (live.gap rel act (.of_forall fun _ => le_rfl) ε he).mono fun _ h => h.1,
    fun ε he => ?_⟩
  rw [zero_add]
  exact (live.gap act rel (.of_forall fun _ => le_rfl) ε he).mono fun _ h => h.2

lemma Green.sensor_joint
    (g : R.Green δ z₀ η) (won : ∃ x, R.Wins x)
    (h : R.Joint δ) : R.Sensor η := by
  simpa only [add_zero] using g.sensor (h.returned g.live won)

variable (R δ)

/-- One local response per shot. -/
abbrev Feed :=
  ∀ j : p.run.Log, R.tour j.1 → Optic p.o S (R.rack.stock j.1)

def Heard (k : R.Feed) :=
  ∀ᶠ j in (p.run.during U).f, ∃ c, R.On δ j c ∧
    ∀ r : R.tour j.1, r.1.Acts p.o.tuner c (k j r)

abbrev feed (k : R.Feed) : R.Conductor := fun j => Camera.joint (k j)

def Follows (i) (b : (p.run i).I → Optic p.o S (R.rack.stock i)) :=
  ∃ m : B.Post (T i) ((R.rack.stock i).lab B.rates S.chassis),
    (p.run i).Receives m (fun j => (b j).cut)

def Individual :=
  ∃ k, R.Heard δ k ∧
    ∀ᶠ i in U.f, ∀ r : R.tour i, R.Follows i (fun j => k ⟨i,j⟩ r)

variable {R δ}

lemma Heard.plays {k} (h : R.Heard δ k) : R.Plays δ (R.feed k) := by
  refine h.mono ?_
  rintro j ⟨c,hc,e⟩
  refine ⟨c,hc,?_,fun _ hm => ⟨_,Camera.plays _ ⟨_,hm⟩,e _⟩⟩
  intro d s l ok
  refine (Camera.loss_joint ..).trans ((Finset.sum_le_sum
    (fun r _ => ok _ r.2 _ (e r))).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]

lemma Individual.joint (h : R.Individual δ) (w : p.run.Works U) : R.Joint δ := by
  obtain ⟨k,hk,e⟩ := h
  refine ⟨_,hk.plays,?_⟩
  have ev : ∀ᶠ i in U.f, ∃ m : B.Cuts S (T i) (R.hull.withZoom (z i)),
      (p.run i).Shadow m (fun j => R.mask (R.feed k) ⟨i,j⟩) := by
    filter_upwards [w,e] with i hi h
    choose m hm using h
    have jpg := Mission.Valid.photo (m := p.run i) hi (R.rack.gate S B i) (x := m)
      (fun j => k ⟨i,j⟩) hm
    exact ⟨_,jpg⟩
  choose! m hm using fun i (h : ∃ m : B.Cuts S (T i) (R.hull.withZoom (z i)),
    (p.run i).Shadow m (fun j => R.mask (R.feed k) ⟨i,j⟩)) => h
  exact ⟨m,ev.mono hm⟩

lemma Green.sensor_individual
    (g : R.Green δ z₀ η) (won : ∃ x, R.Wins x)
    (h : R.Individual δ) : R.Sensor η := g.sensor_joint won (h.joint g.live.works)

lemma Green.fitsTour (g : R.Green δ z₀ η) :
    R.rack.Fits R.tour U B p.o.tuner z₀ :=
  have t : Tendsto (R.D.clock z) U.f (comap Micro.M atTop) :=
    tendsto_comap_iff.mpr (R.w.flight.big _ R.w.fast.1)
  t.eventually g.fits

lemma Green.free (g : R.Green δ z₀ η)
    (h : RollCall p.o p.l p.o.tuner z₀) :
    ∃ k, R.Heard δ k := by
  let Respond (j : p.run.Log) (k : R.tour j.1 → Optic p.o S (R.rack.stock j.1)) :=
    ∃ c, R.On δ j c ∧ ∀ r : R.tour j.1, r.1.Acts p.o.tuner c (k r)
  have ev : ∀ᶠ j in (p.run.during U).f, ∃ k, Respond j k := by
    filter_upwards [g.lit,(p.run.down U).tendsto.eventually g.fitsTour] with j hj e
    obtain ⟨c,hc⟩ := hj
    choose k hk using fun r : R.tour j.1 => h c (e _ r.2)
    exact ⟨k,c,hc,hk⟩
  choose! k hk using fun j (g : ∃ k, Respond j k) => g
  exact ⟨k,ev.mono hk⟩

variable (R δ)

/-- A year passes if some choice of shots on beat has individually
horizontal cuts already in worker stock. -/
def Pass (i) :=
  ∃ k : (p.run i).I → R.tour i → Optic p.o S (R.rack.stock i),
    (∀ r : R.tour i, R.Follows i (fun j => k j r)) ∧
    ∀ᶠ j in (p.run i).U.f, ∃ c, R.On δ ⟨i,j⟩ c ∧
      ∀ r : R.tour i, r.1.Acts p.o.tuner c (k j r)

lemma individual_iff : R.Individual δ ↔ ∀ᶠ i in U.f, R.Pass δ i := by
  constructor
  · rintro ⟨k,h,e⟩
    exact (e.and (U.eventually_bind.mp h)).mono fun i he => ⟨fun j => k ⟨i,j⟩,he⟩
  · intro h
    choose! k hk using fun i (e : R.Pass δ i) => e
    exact ⟨fun j => k j.1 j.2,
      U.eventually_bind.mpr (h.mono fun i hi => (hk i hi).2),
      h.mono fun i hi => (hk i hi).1⟩

end Detector

end OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim
