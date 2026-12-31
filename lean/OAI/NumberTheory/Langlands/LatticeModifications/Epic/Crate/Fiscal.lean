module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Cash
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard
public import OAI.NumberTheory.Langlands.UFrame.Epoch
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Balance

/-!
# The fiscal condition

On an epic crate over an orchard, require exact energy at weak fees,
and the tail/leak inequality. In particular this fixes the price on
hot fees in a way that varies continuously in the pigment.

This lets us roll up *clearance* from inner fibers to an outer limit, if
the fiscal condition holds both at the inner fibers and overall, on the
same stalls. At a hot outer fee we go through full plates on the inner
fibers; they automatically stay full overall, by the price control.

Also, exact invariance of payment, fullness and clearance under
reindexing, via sparse lists.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic

open Filter Mirror Pillar
open scoped Ac Topology

variable {I J : Type} {U : UFrame I} {g : I → Gear} {B : ∀ i, (g i).N}
variable {σ : Type}

namespace Crate

/-- Fiscal condition at pigment `x`: a bridge from geometric energy and
tail estimates to actual coupon prices on an ambient wire. -/
structure Fiscal (O : Orchard σ) (x : σ → ℝ) (p : Crate U g O.S B) : Prop where
  healthy : p.Healthy
  wide : O.wide x
  pay {a} : p.Room a → O.weak x a → p.value a = O.pay x a
  leak {a b r} : p.Room a → p.Room b → O.leak x a b r → p.value b - p.value a ≤ r

variable {S : Type*} {p : Crate U g S B}

/-- Move to another frame, e.g. going into an epoch. -/
def mov (p : Crate U g S B) (W : UFrame I) : Crate W g S B := ⟨p.stall⟩

/-- Move to another frame via a map. -/
def travel (p : Crate U g S B) (V : UFrame J) (f : J → I) :
    Crate V (g ∘ f) S (fun j => B (f j)) :=
  ⟨fun j => p.stall (f j)⟩

variable {a : S → ℝ} {E F : Plate g B}

section Travel

variable {V : UFrame J} (f : V.Reindex U)

lemma travel_deep {t : ℝ} :
    (p.travel V f).Deep t ↔ p.Deep t :=
  and_congr_right fun _ => by symm; exact f.eventually_iff.symm

lemma travel_room :
    (p.travel V f).Room a ↔ p.Room a := by
  simp only [Room, travel_deep]

lemma travel_pays :
    (p.travel V f).Pays a (fun j => E (f j)) ↔ p.Pays a E :=
  forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => by symm; exact f.eventually_iff.symm

lemma travel_below :
    (p.travel V f).Below (fun j => E (f j)) (fun j => F (f j)) ↔ p.Below E F := by
  rw [below_iff, below_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => by symm; exact f.eventually_iff.symm

lemma Pays.travel (h : p.Pays a E) : (p.travel V f).Pays a (fun j => E (f j)) :=
  (travel_pays f).2 h

lemma Healthy.travel (h : p.Healthy) : (p.travel V f).Healthy where
  ci := letI := h.ci; f.ci
  ordered _ := h.ordered _
  mass :=
    h.mass.imp fun _ h' => f.tendsto.eventually h'
  bound n :=
    (h.bound n).imp fun _ h' => f.tendsto.eventually h'
  solvent t ht := by
    obtain ⟨F,pays,c,hc⟩ := h.solvent t ((travel_deep f).mp ht)
    exact ⟨_, pays.travel f, c, f.tendsto.eventually hc⟩

lemma Full.travel (h : p.Full a E) (hp : p.Healthy) (ha : p.Room a) :
    (p.travel V f).Full a (fun j => E (f j)) := by
  apply (h.pays.travel f).full (x := p.value a)
  · intro ε hε
    obtain ⟨l,⟨n,c,hv⟩,hc⟩ := hp.reaches_value ha ε hε
    exact ⟨fun j => l (f j), ⟨n,c,f.tendsto.eventually hv⟩, f.tendsto.eventually hc⟩
  · intro ε hε
    exact f.tendsto.eventually ((h.limit hp ha).eventually (ge_mem_nhds (lt_add_of_pos_right _ hε)))

lemma Healthy.value_travel (hp : p.Healthy) (ha : p.Room a) :
    (p.travel V f).value a = p.value a := by
  obtain ⟨F,h,-⟩ := hp.exists_full ha
  exact tendsto_nhds_unique ((h.travel f hp ha).limit (hp.travel f) ((travel_room f).mpr ha))
    ((h.limit hp ha).comp f.tendsto)

lemma Cleared.travel {warm} (h : p.Cleared warm a E) (hp : p.Healthy) :
    (p.travel V f).Cleared warm a (fun j => E (f j)) := by
  refine ⟨h.pays.travel f, ?_⟩
  intro b hb wb hab F hf
  have hb' := (travel_room f).mp hb
  obtain ⟨G,full,-⟩ := hp.exists_full hb'
  exact ((full.travel f hp hb').spans F hf).trans
    ((travel_below f).mpr (h.covers hb' wb hab G full.pays))

lemma travel_cleared {warm} (hp : p.Healthy) :
    (p.travel V f).Cleared warm a (fun j => E (f j)) ↔ p.Cleared warm a E := by
  refine ⟨fun h => ⟨(travel_pays f).mp h.pays, ?_⟩, fun h => h.travel f hp⟩
  intro b hb wb hab F hf
  exact (travel_below f).mp (h.covers ((travel_room f).mpr hb) wb hab _ (hf.travel f))

lemma Fiscal.travel {O : Orchard σ} {x} {q : Crate U g O.S B}
    (h : q.Fiscal O x) : (q.travel V f).Fiscal O x where
  healthy := h.healthy.travel f
  wide := h.wide
  pay ha hw :=
    (h.healthy.value_travel f ((travel_room f).mp ha)).trans (h.pay ((travel_room f).mp ha) hw)
  leak ha hb hl := by
    replace ha := (travel_room f).mp ha
    replace hb := (travel_room f).mp hb
    rw [h.healthy.value_travel f hb, h.healthy.value_travel f ha]
    exact h.leak ha hb hl

lemma Special.travel {r : ℝ} (h : p.Special E r) :
    (p.travel V f).Special (fun j => E (f j)) r where
  healthy := h.healthy.travel f
  ker_pays ha := (h.ker_pays ((travel_room f).mp ha)).travel f
  slice_full ht :=
    (h.slice_full ((travel_deep f).mp ht)).travel f h.healthy (deep_room ((travel_deep f).mp ht))
  value ht :=
    (h.healthy.value_travel f (deep_room ((travel_deep f).mp ht))).trans
      (h.value ((travel_deep f).mp ht))

end Travel

section Roll

variable (D : U.Epoch)

lemma Pays.of_mov (h : ∀ᶠ i in U.f, (p.mov (D.inn i)).Pays a E) : p.Pays a E :=
  fun n ε hε => D.eventually_iff.mpr (h.mono fun _ hh => hh n ε hε)

lemma Below.of_mov (h : ∀ᶠ i in U.f, (p.mov (D.inn i)).Below E F) : p.Below E F :=
  below_iff.mpr fun ε hε =>
    D.eventually_iff.mpr (h.mono fun _ hh => below_iff.mp hh ε hε)

lemma Room.mov (ha : p.Room a) : ∀ᶠ i in U.f, (p.mov (D.inn i)).Room a := by
  obtain ⟨ha,t,⟨ht,ht'⟩,he⟩ := ha
  exact (D.eventually_iff.mp ht').mono fun _ hi => ⟨ha,t,⟨ht, hi⟩,he⟩

lemma Full.congr_plate (h : p.Full a E) (e : ∀ᶠ i in U.f, F i = E i) :
    p.Full a F where
  pays := h.pays.mono (e.mono fun _ hi => hi.le)
  spans G hg := (h.spans G hg).trans (.of_eventually (e.mono fun _ hi => hi.ge))

lemma Room.inner_full (ha : p.Room a) (h : ∀ᶠ i in U.f, (p.mov (D.inn i)).Healthy) :
    ∃ E, ∀ᶠ i in U.f, (p.mov (D.inn i)).Full a E := by
  classical
  let F (V : UFrame I) := Classical.epsilon (fun E => (p.mov V).Full a E)
  refine ⟨fun j => F (D.inn j) j, ?_⟩
  filter_upwards [h, ha.mov D, D.fixed] with i hi ha' he
  have hf : (p.mov (D.inn i)).Full a (F (D.inn i)) :=
    Classical.epsilon_spec ((hi.exists_full ha').imp (fun _ h' => h'.1))
  exact hf.congr_plate (he.mono fun _ hj => congrFun (congrArg F hj) _)

/-- Fullness survives coarsening if values agree in the limit. -/
lemma Full.of_mov (hp : p.Healthy) (ha : p.Room a)
    (h : ∀ᶠ i in U.f, (p.mov (D.inn i)).Healthy)
    (he : ∀ᶠ i in U.f, (p.mov (D.inn i)).Full a E)
    (t : Tendsto (fun i => (p.mov (D.inn i)).value a) U.f (𝓝 (p.value a))) :
    p.Full a E := by
  refine hp.full ha (Pays.of_mov D (he.mono fun _ hh => hh.pays)) ?_
  intro ε hε
  apply D.eventually_iff.mpr
  filter_upwards [h, ha.mov D, he, t.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))]
    with i hi ha' he' hlt
  exact (he'.limit hi ha').eventually (ge_mem_nhds hlt)

variable {O : Orchard σ} {x : σ → ℝ} {y : I → σ → ℝ}
  {q : Crate U g O.S B} {b : O.Fee}

/-- Under fiscal assumptions the values of hot fees survive coarsening. -/
lemma Fiscal.mov_value (hq : q.Fiscal O x) (s : O.Sound)
    (h : ∀ᶠ i in U.f, (q.mov (D.inn i)).Fiscal O (y i))
    (t : Tendsto y U.f (𝓝 x)) (rb : q.Room b) (w : O.hot x b) :
    Tendsto (fun i => (q.mov (D.inn i)).value b) U.f (𝓝 (q.value b)) := by
  rw [hq.pay rb (s.hot_weak w)]
  refine (((s.pay_continuous (s.mem (s.hot_weak w))).tendsto x).comp t).congr' ?_
  filter_upwards [h, rb.mov D, t.eventually (s.hot_nhds w)] with _ hi hr hw
  exact (hi.pay hr (s.hot_weak hw)).symm

/-- Clearance (using hot fees) survives coarsening. -/
lemma Fiscal.mov_cleared (hq : q.Fiscal O x) (s : O.Sound)
    (h : ∀ᶠ i in U.f, (q.mov (D.inn i)).Fiscal O (y i))
    (t : Tendsto y U.f (𝓝 x))
    (he : ∀ᶠ i in U.f, (q.mov (D.inn i)).Cleared (O.hot (y i)) b E) :
    q.Cleared (O.hot x) b E := by
  refine ⟨Pays.of_mov D (he.mono fun _ hh => hh.pays), ?_⟩
  intro c rc wc hbc G hg
  have hp := h.mono fun _ hh => hh.healthy
  obtain ⟨F,hf⟩ := rc.inner_full D hp
  have full := Full.of_mov D hq.healthy rc hp hf (hq.mov_value D s h t rc wc)
  refine (full.spans G hg).trans (Below.of_mov D ?_)
  filter_upwards [hf, he, rc.mov D, t.eventually (s.hot_nhds wc)] with _ hf' he' hr hw
  exact he'.covers hr hw hbc F hf'.pays

end Roll
end Crate
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
