module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Drum
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Gantry
import OAI.NumberTheory.Langlands.Cube.LayerEff
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.NestDock

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

/-!
## Launch criterion for rises
-/

public section

open _root_.CategoryTheory DG PIT Emission Supply _root_.Filter

namespace Nest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {L : Type} [SmallCategory L]
variable [Serre.Available.{0}] (n : Nest K T L)

open Cube CategoryTheory.Limits

variable {n} {s : Lot n.H} {p : Parking.Spot n.U n.H.region}
    {l : PIT.Launch n.M Idle}
    (g : Gantry.Ready l s p)

/-- Launch cube extending plate on right. Compare with plates on launch-dressed cells. -/
def glance (a : s.yard n.v) (u : L)
    (h : ∀ x, n.Dry (g.dress n.v x) a u) :
    Vtx l.n ⥤ n.bill.reader.heart.C where
  obj x := n.box a u (l.obj x).box
  map e := n.slip a u (l.board.map (Cube.le e))
  map_id x := by
    have t := (g.id x).wl (n.drum a u).sheet.box
    rw [MX.wl_id] at t
    exact (postmark_same t).trans (postmark_id (h x).ok)
  map_comp {x y z} e f := by
    have t := (g.seq (Cube.le e) (Cube.le f)).wl (n.drum a u).sheet.box
    rw [MX.wl_seq] at t
    exact (postmark_same t).symm.trans (postmark_seq (h x).ok (h y).ok (h z).ok _ _)

lemma glance_clear (a : s.yard n.v) (u : L)
    (h : ∀ x, n.Dry (g.dress n.v x) a u)
    (ok : n.bill.reader.Exact (l.board.wl (n.drum a u).sheet)) :
    cpx.Acyclic (tot (glance g a u h)) := by
  rw [acyclic_tot_iff]
  exact ok

lemma Valid.fly [MoritaLaw] (h : n.Valid) (a : s.yard n.v)
    (ok : ∀ᶠ u in n.high, n.bill.reader.Exact (l.board.wl (n.drum a u).sheet)) :
    IsZero (n.j.h.obj (tot (g.cube h.hinge a))) := by
  apply h.address.null h.hinge h.shows h.read (g.cube h.hinge a)
    (fun {x y} e => (g.dress n.v x).stripe (g.dress n.v y) (l.board.map e) a)
    (fun f => (g.tagged n.v (Cube.le f)).posts a)
  filter_upwards [ok, eventually_all.mpr (fun x => h.dry (g.dress n.v x) a)] with u t hd
  exact ⟨glance g a u hd, glance_clear g a u hd t,
    fun x => (hd x).iso, fun {x y} e => (hd x).comm (hd y) (l.board.map (Cube.le e))⟩

lemma Valid.gantryLive (h : n.Valid) (a : s.yard n.v)
    (g : Gantry.Ready l s p) :
    ∀ᶠ u in n.high, (l.board.wl (n.drum a u).sheet).Live n.e.head := by
  filter_upwards [eventually_all.mpr
    (fun x => h.live (n.node ((g.dress n.v x).obj a)))] with u hu x
  have b : n.e.head.Live
      (n.abacus.plate n.bill (n.node ((g.dress n.v x).obj a)) u).tag := hu x
  unfold PIT.Heading.Live at b ⊢
  refine (congrArg₂ n.e.head.live ?_ (Subsingleton.elim ..)).mp b
  change 0 + (a.grain.width + level x • l.fee.width) + (n.ruler.sheet u).tag.width =
    0 + (a.grain.width + (n.ruler.sheet u).tag.width) + level x • l.fee.width
  rw [zero_add, zero_add, add_right_comm]

lemma Valid.loft [MoritaLaw] (h : n.Valid)
    (ok : l.OK n.e n.H.roles p.spare) (a : s.yard n.v) :
    IsZero (n.j.h.obj (tot (g.cube h.hinge a))) := by
  apply h.fly
  filter_upwards [h.gantryLive a g] with u live
  exact h.stocked.choose_spec.verified.launch _ _ ⟨_,_,ok⟩
    (h.drumOK a u) (h.drumUse a u g.usage (g.fresh _ a.grown)) live

end Nest

end

/-!
## Advancement for the nest
-/

@[expose] public section

open _root_.CategoryTheory DG PIT Emission Supply _root_.Filter

namespace Nest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {L : Type} [SmallCategory L]
variable [Serre.Available.{0}] (n : Nest K T L)

open Parking
variable {n} {s : Lot n.H}

/-- Coarse RoleSpare cover, no buffer limit needed since lot finite. -/
lemma cover (fin : s.goods.Finite) :
    ∃ D, RoleSpare n.U D ∧ ∀ a ∈ s.goods, ∀ i, a.w i ⊆ D i := by
  have h (S : Set (Grain n.M.N)) (f : S.Finite) (sub : S ⊆ s.goods) :
      ∃ D, RoleSpare n.U D ∧ ∀ a ∈ S, ∀ i, a.w i ⊆ D i := by
    induction S, f using Set.Finite.induction_on with
    | empty => exact ⟨_, Buffered.empty, by simp⟩
    | @insert a S _ _ ih =>
      rw [Set.insert_subset_iff] at sub
      obtain ⟨D,hD,kD⟩ := ih sub.2
      refine ⟨_, (s.grown sub.1).usage.spare.roleSpare.union hD, ?_⟩
      rintro b (rfl|hb) i
      · exact Finset.subset_union_left
      · exact (kD b hb _).trans Finset.subset_union_right
  exact h _ fin (subset_refl _)

lemma gap {w} (supp : n.F.supports w) (fin : s.goods.Finite) :
    ∃ z, n.e.head.cone.Pos (Lab.qr z) ∧
      ∀ t : Entry I Idle, n.F.supports t.width → n.e.head.lab t = z →
        0 ≤ t.width ∧ ∀ a ∈ s.goods, w ≤ a.width + t.width := by
  obtain ⟨r,hr⟩ := (fin.image (fun a => w - a.width)).bddAbove
  refine ⟨fun i => max 1 (r i), fun i => ?_, fun t ht e => ?_⟩
  · change (0 : ℝ) < ↑(max 1 (r i))
    exact_mod_cast zero_lt_one.trans_le (le_max_left _ _)
  · constructor
    · intro c
      change 0 ≤ _
      by_cases h : c ∈ n.F
      · have v : t.width c = max 1 (r c) := congrFun e ⟨c,h⟩
        exact v.symm ▸ (zero_le_one.trans (le_max_left _ _))
      · exact (ht _ h).ge
    · intro a ha c
      change w c ≤ a.width c + t.width c
      by_cases h : c ∈ n.F
      · have v : t.width c = max 1 (r c) := congrFun e ⟨c,h⟩
        rw [v, ← sub_le_iff_le_add']
        exact (hr (Set.mem_image_of_mem _ ha) c).trans (le_max_right _ _)
      · rw [supp _ h, ht _ h, (s.grown ha).width.supports _ h, add_zero]

section

variable {p : Spot n.U n.H.region} {l : PIT.Launch n.M Idle}
    (g : Gantry.Ready l s p)

lemma rider : Filler.Feathery n.st (g.dress n.v ⊥).batch where
  terms := g.sound.mono fun i hi t =>
    ⟨∅, hi.1.bot.trans deg_empty.symm, Finset.empty_subset _, Tokens.fits_empty _, Tokens.width_empty⟩
  wt := tendsto_const_nhds.congr' (g.sound.mono fun i hi => by
    change 1 = ∑ _ : Unit, (n.M.bench i).rank (l.q i).ped
    simp only [Fintype.sum_unique, hi.1.rank])

lemma rider_sub (i) : (g.dress n.v ⊥).batch.use i ⊆ l.all i := by
  intro x hx
  obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp hx
  exact Gantry.sub l ⊥ i h

include g in
lemma Valid.boots [MoritaLaw] [Filler.Law] {pb j d} (h : n.Valid)
    (age : n.x.Age n.U pb j d n.F n.m)
    {w} (ok : l.OK n.e n.H.roles p.spare)
    (pos : 0 ≤ l.fee.width) (ht : ∀ a ∈ s.goods, w ≤ a.width + l.fee.width) :
    Booster n.j (s.visit n.v p) (fun a => w ≤ a.grain.width) := by
  refine g.boosts h.hinge n.j pos ht ?_ (h.loft g ok)
  refine h.cash age.aboard age.lamp p _ (rider g)
    (g.usage.mono (.of_forall (rider_sub g))) ?_ ?_
  · exact fun a ha => (g.fresh a ha).mono fun i hi => hi.mono_right (rider_sub g i)
  · exact fun a => ((g.ticks a ⊥).and g.pos).mono fun _ hi =>
      le_trans (le_add_of_nonneg_right (nsmul_nonneg hi.2 _)) hi.1.ge

end

theorem Valid.rises [MoritaLaw] [Filler.Law] {pb j d} (h : n.Valid)
    (age : n.x.Age n.U pb j d n.F n.m) :
    AdvancesLots n := by
  intro w supp s fin p
  obtain ⟨z,hz,gap⟩ := gap (n := n) supp fin
  obtain ⟨D,hD,cover⟩ := cover fin
  have rise : n.e.Rise := h.stocked.choose_spec.rise
  obtain ⟨l,ok,avoid,_,e,_⟩ :=
    rise z hz n.H.roles p.spare age.scenery.rolesSeed p.bank D hD n.stamp h.setup.stamp.1
  obtain ⟨pos,ht⟩ := gap l.fee ok.width.supports e
  have ready : Gantry.Ready l s p :=
    ⟨ok.sound, ok.width, ok.usage, ok.support, ok.width.le.mono fun _ => le_trans pos,
     fun a ha => avoid.mono fun i hi => hi.mono_left (cover a ha i)⟩
  exact h.boots ready age ok pos ht

end Nest

end

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
