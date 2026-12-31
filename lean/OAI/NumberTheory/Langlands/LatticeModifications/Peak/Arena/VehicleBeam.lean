module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.VehicleMotor
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Vehicle rays: paying at every picker

Solar preimage tests in the escort cover both directions needed
for paying a vertical shift in the annual bakery. Thus a beam at
each picker and hence emissions through the orders.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
open PIT Supply Pillar Wall Filter Lab
open scoped Ac

variable {I : Type} {B : Machine I}

private lemma beam_ble {s : Station I} {p : Lamps B} {m} {X : ∀ i, (p i).C}
    {U V W : ∀ i, Sb (X i)} (f : Ble s p m V W) (e : ∀ i, U i ≤ V i) :
    Ble s p m U W := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds f ?_ ?_
  · exact fun i => div_nonneg ((p i).ν_nonneg _) ((s.s i).unit_pos _).le
  · exact fun i => div_le_div_of_nonneg_right
      ((p i).ν_monic (Sb.ofLE_monic ((W i).proj.push_mono (e i)))) ((s.s i).unit_pos _).le

variable {r : Roster} {S : Wall.Shape r}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {k : v.Pick}

private lemma from_preimage {a : Month P k} (g : a.Valid) {z : Sun v.machine}
    {t : ℝ} (ht : 0 ≤ t) (p : Preimage a z (fun _ => t)) (j) :
    Bakery.Shift (v := (P.office k).toViewer) a.q j z t where
  nonneg := ht
  le h d hd := p.sends h d hd
  ge h _ hd :=
    beam_ble (p.back h _ (hd.shift g.ready.sound g.ready.window.le)) (fun _ => inf_le_right)

private lemma zone_vertical {w : Qty} {b : v.Yaw} (h : v.m.zone w b) {d : v.m.Q.Yaw}
    (he : d ∈ v.m.Q.costs.E) :
    v.m.zone (w + 0) (b + ((0,d) : v.Yaw)) := by
  rw [add_zero]
  rcases h with ⟨s,h,r⟩
  refine ⟨s,?_,?_⟩
  · simpa only [v.m.label_def, ← v.m.tag_qr, v.m.width_tag, Prod.fst_add, add_zero] using h
  · rw [v.m.label_fee, Prod.snd_add, map_add, map_add]
    rw [v.m.label_fee] at r
    exact r.add (v.m.Q.costs.eff ⟨d,he⟩).effective

private lemma clear_beam {a : Month P k} (g : a.Valid)
    {d} {z : Sun v.machine} {kill} (he : d ∈ v.m.Q.costs.E)
    (cl : Clears a d z kill) :
    ∃ t, (a.recipe v.sight).Beam (v := (P.office k).toViewer) z (0,d) t kill := by
  obtain ⟨⟨t,ht,e,large⟩,p⟩ := cl
  rw [e] at p
  exact ⟨t, {
    fee := e
    aperture := rfl
    raises := fun _ _ h => zone_vertical h he
    shift := fun _ => from_preimage g ht p _
    kill := large
  }⟩

variable [Bakery.Kit]

private lemma clear_pays {a : Month P k} (g : a.Valid) (h : v.m.Good) (l : v.m.HasLanes)
    {d} {z : Sun v.machine} {kill} (he : d ∈ v.m.Q.costs.E)
    (cl : Clears a d z kill) :
    z.Pays v.st v.head (P.office k) (0,d) kill := by
  obtain ⟨t,b⟩ := clear_beam g he cl
  have p : z.Pays v.wide v.sight.head (a.booth v.sight) (0,d) kill :=
    Bakery.Kit.beam v.mild g.ready (g.recipe _ l h) _ _ t _ b
  rw [g.office] at p
  exact {
    raises := p.raises
    sends := fun r b A m w => p.sends r b A m (widen_ord w)
    kills := fun r e A m w => p.kills r e A m (widen_ord w)
    epi := fun r s A m w => p.epi r s A m (widen_ord w)
    mono := fun r s A m w => p.mono r s A m (widen_ord w)
  }

variable {a : Appointment P} {x : Pod S B} {i : v.Ramp x} {c : Caller x L}

lemma Passenger.emits (h : Passenger a i c) {b f kill}
    (e : c.rays b f kill) :
    (v.solar f).Emits v.st.U P.bids ((v.legacy i).yaw b) kill := by
  have he : i.map.yaw b ∈ v.m.Q.costs.E :=
    (h.ramp.eff v.U (h.noon.eff e)).2
  have em (k) := (h.harbor k).emits _ _ _
    (clear_pays (h.month k) h.good h.lanes he ((h.escort k).clears e))
  exact {
    pulse := fun q eq k => (em k).pulse q eq
    kill := fun eq k => (em k).kill eq
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
