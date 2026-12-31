module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mission
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Tariff
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Store

/-!
# Exchange rates

Comparing era cuts at the two ends of an arithmetic mission.
There is an ambient gauge (remote) and there are local units
(actual). We need their ratio to tend to a positive finite number.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Filter _root_.Topology

lemma Tariff.paid_iff {I : Type*} {L : I → Type*} [∀ i, Lattice (L i)]
    [∀ i, OrderBot (L i)] [∀ i, Ranked (L i)]
    {U : UFrame I} (T : Tariff U L) (x) :
    T.Paid x ↔ ∃ r, Tendsto (fun i => rk (x i) / T.fee i) U.f (𝓝 r) := by
  exact ⟨fun h => ⟨_,h.tracks.tendsto_rk⟩,
    fun ⟨r,h⟩ => ⟨r+1,h.eventually (ge_mem_nhds (lt_add_one _))⟩⟩

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
variable {I : Type}

section
variable (S) (X : I → WireSys B.N) (w : I → Sigils)

abbrev Remote := ∀ i, B.Cuts S (X i) (w i)

abbrev remoteTariff (U : UFrame I) (g : I → ℝ) :
    Tariff U (fun i => B.Cuts S (X i) (w i)) where
  fee i := max (g i) 0
  nonneg := Eventually.of_forall fun _ => le_max_right ..
  base _ := by simp

end

variable [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p}
  {y : ℕ → S.QuakeShape} {X : I → WireSys B.N}
  (r : Mission.Run X o l y) (U : UFrame I) (w : I → Sigils)

abbrev siteTariff :
    Tariff (r.during U) (fun j => o.Cuts S (w j.1)) where
  fee j := (r.site j).unit B.gears (w j.1)
  nonneg := Eventually.of_forall fun _ => (Terrain.unit_pos ..).le
  base _ := by simp

structure Calibrated (g : I → ℝ) (c : ℝ) : Prop where
  works : r.Works U
  pos : 0 < c
  charge : ∀ᶠ i in U.f, 0 < g i
  rate : Tendsto (fun j => g j.1 / (r.site j).unit B.gears (w j.1)) (r.during U).f (𝓝 c)

def exchange (g : I → ℝ) (k : (remoteTariff S X w U g).Space) :=
  (siteTariff r U w).val (r.lifted ((remoteTariff S X w U g).rep k))

namespace Calibrated
variable {r U w} {g : I → ℝ} {c : ℝ} (h : Calibrated r U w g c)
include h

private lemma lim_iff {a : I → ℝ} {b : r.Log → ℝ}
    (e : ∀ (t : I → ℝ), (∀ i, 0 < t i) →
      ∀ᶠ j in (r.during U).f, |b j - a j.1| < t j.1)
    {d : ℝ} :
    Tendsto (fun j => b j / (siteTariff r U w).fee j) (r.during U).f (𝓝 (d*c)) ↔
      Tendsto (fun i => a i / (remoteTariff S X w U g).fee i) U.f (𝓝 d) := by
  have p : ∀ᶠ j in (r.during U).f, 0 < g j.1 := (r.down U).tendsto.eventually h.charge
  have err : Tendsto (fun j => b j / g j.1 - a j.1 / g j.1) (r.during U).f (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have t (i) : 0 < if 0 < g i then ε * g i else 1 := by
      split
      · exact mul_pos hε ‹_›
      · exact one_pos
    filter_upwards [p,e _ t] with j pj ej
    rw [ite_eq_left pj] at ej
    rw [Real.dist_eq,sub_zero,← sub_div,abs_div,abs_of_pos pj]
    exact (div_lt_iff₀ pj).mpr ej
  rw [← (r.down U).map_eq, tendsto_map'_iff]
  change _ ↔ Tendsto (fun j : r.Log => a j.1 / max (g j.1) 0) _ _
  constructor
  · intro ht
    have t := (ht.div h.rate h.pos.ne').sub err
    rw [mul_div_cancel_right₀ _ h.pos.ne',sub_zero] at t
    refine t.congr' ?_
    filter_upwards [p] with j pj
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ ((Terrain.unit_pos ..).ne'), sub_sub_cancel,
      max_eq_left pj.le]
  · intro ht
    have t := (err.add ht).mul h.rate
    rw [zero_add] at t
    refine t.congr' ?_
    filter_upwards [p] with j pj
    rw [max_eq_left pj.le,sub_add_cancel,div_mul_div_cancel₀ pj.ne']

variable {x x' : Remote S X w} {z z' : r.Actual w} {d : ℝ}

lemma gap_iff (e : r.Takes U x z) (e' : r.Takes U x' z') :
    Tendsto (fun j => gap (z j) (z' j) / (siteTariff r U w).fee j) (r.during U).f (𝓝 (d*c)) ↔
      Tendsto (fun i => gap (x i) (x' i) / (remoteTariff S X w U g).fee i) U.f (𝓝 d) :=
  h.lim_iff (a := fun i => gap (x i) (x' i)) (b := fun j => gap (z j) (z' j)) fun _ => h.works.gap e e'

lemma rank_iff (e : r.Takes U x z) :
    Tendsto (fun j => rk (z j) / (siteTariff r U w).fee j) (r.during U).f (𝓝 (d*c)) ↔
      Tendsto (fun i => rk (x i) / (remoteTariff S X w U g).fee i) U.f (𝓝 d) :=
  h.lim_iff (a := fun i => rk (x i)) (b := fun j => rk (z j)) fun _ => h.works.rank e

lemma paid_iff (e : r.Takes U x z) :
    (siteTariff r U w).Paid z ↔ (remoteTariff S X w U g).Paid x := by
  rw [Tariff.paid_iff,Tariff.paid_iff]
  constructor
  · rintro ⟨d,t⟩
    refine ⟨d/c,(h.rank_iff e).mp ?_⟩
    rwa [div_mul_cancel₀ _ h.pos.ne']
  · rintro ⟨_,t⟩
    exact ⟨_,(h.rank_iff e).mpr t⟩

variable {j k : (remoteTariff S X w U g).Space}

private lemma order (e : r.Takes U x z) (e' : r.Takes U x' z')
    (t : (remoteTariff S X w U g).Tracks x j) (t' : (remoteTariff S X w U g).Tracks x' k)
    (le : j ≤ k) :
    (siteTariff r U w).val z ≤ (siteTariff r U w).val z' := by
  refine (((h.paid_iff e).mpr t.1).tracks.le_iff
    ((h.paid_iff e').mpr t'.1).tracks).mpr ?_
  have := (h.gap_iff e e').mpr ((t.le_iff t').mp le)
  rwa [zero_mul] at this

lemma tracks (e : r.Takes U x z) (t : (remoteTariff S X w U g).Tracks x k) :
    (siteTariff r U w).Tracks z (exchange r U w g k) :=
  ⟨(h.paid_iff e).mpr t.1,
    le_antisymm (h.order e (h.works.takes _) t ((remoteTariff S X w U g).tracks_rep _) le_rfl)
      (h.order (h.works.takes _) e ((remoteTariff S X w U g).tracks_rep _) t le_rfl)⟩

lemma tracks_lift (t : (remoteTariff S X w U g).Tracks x k) :
    (siteTariff r U w).Tracks (r.lifted x) (exchange r U w g k) :=
  h.tracks (h.works.takes _) t

private lemma takes_bot : r.Takes U (w:=w) ⊥ ⊥ :=
  Eventually.mono h.works fun _ hi => hi.bot

private lemma takes_sup (e : r.Takes U x z) (e' : r.Takes U x' z') :
    r.Takes U (x ⊔ x') (z ⊔ z') := by
  filter_upwards [h.works,e,e'] with i hi using hi.sup

lemma rail : Rail (exchange r U w g) c := by
  refine ⟨h.pos,?_,?_,?_⟩
  · exact (h.tracks h.takes_bot ((remoteTariff S X w U g).tracks_bot)).2.symm.trans
      (siteTariff r U w).tracks_bot.2
  · intro j k
    have a := (remoteTariff S X w U g).tracks_rep j
    have b := (remoteTariff S X w U g).tracks_rep k
    exact (h.tracks (h.takes_sup (h.works.takes _) (h.works.takes _)) (a.sup b)).2.symm.trans
      ((h.tracks_lift a).sup (h.tracks_lift b)).2
  · intro k
    have a := (remoteTariff S X w U g).tracks_rep k
    exact tendsto_nhds_unique (h.tracks_lift a).tendsto_rk
      ((h.rank_iff (h.works.takes _)).mpr a.tendsto_rk)

lemma tracks_iff (e : r.Takes U x z) {m} :
    (siteTariff r U w).Tracks z m ↔
      ∃ k, (remoteTariff S X w U g).Tracks x k ∧ exchange r U w g k = m := by
  constructor
  · intro a
    have t := ((h.paid_iff e).mp a.1).tracks
    exact ⟨_,t,(h.tracks e t).2.symm.trans a.2⟩
  · rintro ⟨_,t,rfl⟩
    exact h.tracks e t

end Calibrated

end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
