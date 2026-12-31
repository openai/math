module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Dancer.Recital
public import OAI.NumberTheory.Langlands.LatticeModifications.Corner
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Hits
import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Slide
public import OAI.NumberTheory.Langlands.LatticeModifications.Sound

/-!
# Corner tickets

Apply the monicity lemma in a huge category at the recital product
limit. Return finite corner estimates with arbitrarily small error.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal

open Crystal MeasureTheory Set
open scoped Pointwise Topology


namespace Dancer

variable {I : Type} {g : I → Gear} {U : UFrame I}
  {X Y Z : Wire g} {ι : Type} [Fintype ι]
  {Q : Aperture ι} {x : Dancer ι U X} {y : Dancer ι U Y} {z : Dancer ι U Z}
  {f : Pair X Y Z} {m : I → ℝ} {v : ι → ℝ}

namespace Recital
variable (r : Recital y Q v)

abbrev Year := r.J × I
abbrev world := r.V.prod U
abbrev play (j : r.Year) := r.w j.1 j.2
abbrev carrier (j) := (r.play j).carrier

lemma ready : ∀ᶠ j in r.world.f, (g j.2).g.rank (r.carrier j) = 1 :=
  (r.V.eventually_prod).mpr (Eventually.of_forall r.rank)

lemma win {p : ∀ i, Spigot (Y i) → Prop}
    (h : ∀ᶠ j in r.world.f, p j.2 (r.play j)) : ∀ᶠ i in U.f, ∃ w, p i w := by
  obtain ⟨_, hj⟩ := ((r.V.eventually_prod).mp h).exists
  exact hj.mono fun _ hi => ⟨_, hi⟩

private def sound (m : I → ℝ) : Sound r.world where
  width _ := 1
  unit j := if 0 < m j.2 then m j.2 else 1
  width_pos _ := zero_lt_one
  unit_pos _ := by split <;> simp_all

private theorem scale (m : I → ℝ) {j : r.Year} (hp : 0 < m j.2) :
    (r.sound m).scale j = m j.2 := by simp [Sound.scale, sound, hp]

private abbrev room (X : Wire g) (j : r.Year) :=
  (g j.2).c.ev (X j.2 ⊗ₒ r.carrier j)


variable [Serre.Available.{0}]

private theorem outer (a b : ∀ j, Sb (r.room X j))
    (pos : ∀ᶠ i in U.f, 0 < m i) :
    Tendsto (fun j => gain U m (fun i => gap (a (j,i)) (b (j,i)))) r.V.f
      (𝓝 ((elen _).eGap ((r.sound m).sub a) ((r.sound m).sub b))) := by
  intro s hs
  obtain ⟨c, hc, cl, sub⟩ := exists_mem_nhds_isClosed_subset hs
  exact (((r.V.eventually_prod).mp
    (((r.sound m).tendsto_eGap a b).eventually (show ∀ᶠ x in _, x ∈ c from hc))).mono
      fun j hj => sub (cl.mem_of_tendsto (gain_tendsto' pos _)
        ((pos.and hj).mono fun i h => by
          simpa only [r.scale m (j := (j,i)) h.1] using h.2)))


private def cut (a : Cut X) (j) : Sb (r.room X j) :=
  (g j.2).c.wr (a j.2) (r.carrier j)

private def edgeCut (m : I → ℝ) (a : Cut X) :=
  (r.sound m).sub (r.cut a)

private lemma eGap (pos : ∀ᶠ i in U.f, 0 < m i) (a b : Cut X) :
    (elen _).eGap (r.edgeCut m a) (r.edgeCut m b) = edge U m a b := by
  refine tendsto_nhds_unique (r.outer _ _ pos) (tendsto_const_nhds.congr fun j => ?_)
  symm
  refine gain_congr _ ((r.rank j).mono fun i hi => ?_)
  dsimp only
  rw [cut, cut, Palet.gap_wr, hi, mul_one]


private def screen (pos : ∀ᶠ i in U.f, 0 < m i)
    (x : Dancer ι U X) (h : m =ᶠ[U.f] x.m) :
    Screen ι ((r.sound m).base (r.room X)) where
  B := x.panel.B
  B_pos := x.panel.B_pos
  u := x.panel.u
  u_pos := x.panel.u_pos
  mask s := r.edgeCut m (x.key s)
  eGap hs ht :=
    (r.eGap pos _ _).trans ((gain_meter _ h).trans
      ((x.plays_key hs).edge_eq (x.plays_key ht)))

private lemma cut_eq (pos : ∀ᶠ i in U.f, 0 < m i) (h : m =ᶠ[U.f] x.m)
    {a s} (ha : x.Plays s a) :
    r.edgeCut m a = (r.screen pos x h).mask s := by
  change _ = r.edgeCut m _
  rw [le_antisymm_iff, ← (elen_faithful _).eGap_eq_zero,
    ← (elen_faithful _).eGap_eq_zero (S := r.edgeCut m (x.key s)),
    r.eGap pos, r.eGap pos]
  exact ⟨(gain_meter _ h).trans (x.edge_zero.mpr (by rw [ha.sings, (x.plays_key ha.meas).sings])),
    (gain_meter _ h).trans (x.edge_zero.mpr (by rw [ha.sings, (x.plays_key ha.meas).sings]))⟩


private def run (f : Pair X Y Z) (j : r.Year) : Mor (r.room X j) (r.room Z j) :=
  (g j.2).c.ev.map (Palet.plug (r.play j).val (f j.2))

private def lift (m : I → ℝ) (f : Pair X Y Z) := (r.sound m).map (r.run f)


private lemma tendsto_cash (f : Pair X Y Z) (pos : ∀ᶠ i in U.f, 0 < m i)
    (a : Cut X) (c : Cut Z) :
    Tendsto (fun j => cash U m (r.w j) a f c) r.V.f
      (𝓝 ((elen _).eGap ((r.lift m f).push (r.edgeCut m a)) (r.edgeCut m c))) := by
  rw [lift, edgeCut, ← Sound.sub_push]
  refine (r.outer _ _ pos).congr fun j => gain_congr _ (.of_forall fun i => ?_)
  dsimp only
  rw [Palet.fee, Palet.cost_gap]
  rfl

private lemma slide (b : Beat Q f x y z m) :
    Slide Q v (r.screen b.pos x b.input) (r.screen b.pos z b.output) (r.lift m f) where
  hit_open hs ht h :=
    (elen_faithful _).eGap_eq_zero.mp
      (tendsto_nhds_unique_of_eventuallyEq (r.tendsto_cash _ b.pos _ _)
        tendsto_const_nhds (r.upper b hs ht h))
  pay {p a t} ha hp ht h := by
    let A := x.panel.u * volume.real (Q.packet p a)
    have lim : Tendsto (fun e => A * (1 - e)) (𝓝[>] (0:ℝ)) (𝓝 A) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (((tendsto_id (x := 𝓝 (0:ℝ))).const_sub 1).const_mul A)
    refine le_of_tendsto (ENNReal.tendsto_ofReal lim) ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    exact ge_of_tendsto (r.tendsto_cash _ b.pos _ _) (r.lower b ha hp ht h he)


private lemma estimate {s t : ∀ j, Sb (r.room X j)}
    (pos : ∀ᶠ i in U.f, 0 < m i)
    (h : (r.sound m).sub s ≤ (r.sound m).sub t)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ j in r.world.f, gap (s j) (t j) ≤ e * m j.2 := by
  have pp : ∀ᶠ j in r.world.f, 0 < m j.2 :=
    (r.V.eventually_prod).mpr (.of_forall fun _ => pos)
  filter_upwards [pp, ((r.sound m).sub_le_iff ..).mp h e he] with _ pj hj
  rwa [r.scale m pj] at hj


variable {s t u : Set (ι → ℝ)} {a l : Cut X} {c : Cut Z} {e : ℝ}

lemma hit (b : Beat Q f x y z m) (he : 0 < e)
    (ha : x.Plays s a) (hc : z.Plays t c)
    (h : ∀ y ∈ s, y ∈ x.panel.region → y + v ∈ t) :
    ∀ᶠ j in r.world.f, (g j.2).g.Hits ((g j.2).c.wr (a j.2) _)
      (Palet.plug (r.play j).val (f j.2)) ((g j.2).c.wr (c j.2) _) (e * m j.2) := by
  have le := (r.slide b).hit ha.meas hc.meas h
  rw [← r.cut_eq _ _ ha, ← r.cut_eq _ _ hc, lift, edgeCut, ← Sound.sub_push] at le
  filter_upwards [r.estimate b.pos le he] with j hj
  rw [Gadget.Hits, Palet.cost_gap]
  exact hj


lemma find (b : Beat Q f x y z m) (he : 0 < e)
    (ha : x.Plays s a) (hc : z.Plays t c) (hl : x.Plays u l)
    (h : ∀ y ∈ s, y ∈ x.panel.region → y + v ∈ t → y ∈ u) :
    ∀ᶠ j in r.world.f, (g j.2).g.Finds ((g j.2).c.wr (a j.2) _)
      (Palet.plug (r.play j).val (f j.2)) ((g j.2).c.wr (c j.2) _)
      ((g j.2).c.wr (l j.2) _) (e * m j.2) := by
  have le := (r.slide b).find ha.meas hc.meas hl.meas h
  rw [← r.cut_eq _ _ ha, ← r.cut_eq _ _ hc, ← r.cut_eq _ _ hl,
    lift, edgeCut, edgeCut, ← Sound.sub_pull, ← Sound.sub_inf] at le
  filter_upwards [r.estimate b.pos le he] with j hj
  rw [Gadget.finds_iff]
  exact hj

end Recital
end Dancer
end OAI.NumberTheory.Langlands.LatticeModifications.Hum
