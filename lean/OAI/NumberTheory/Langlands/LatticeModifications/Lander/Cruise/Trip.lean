module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Excursion
import OAI.NumberTheory.Langlands.BranchPlay

/-!
# Era trips

Unit and tour trips as refuellings.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander
open Supply Filter Costume Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}

open scoped Topology
variable {P : Plate l E s} {T : Theme I} {x : Yearly E T} {v : ∀ i, (x i).View}
  {m : T.Records} {d : Deck U} {n : (s.theme J).Records}
  {e : J → ℝ} {t : J → Terrain l y} {f h : Face}
  {q : Fuel} {r : I → Schedule S.clock} {u : ℝ}

namespace Cruise

section

variable (P x v m) (W : I → UFrame J) (t e n)

private def direct : Cruise P x v m y where
  J _ := J
  W := W
  target w := t w.2
  width w := e w.2
  plan w := (n w.2).plan
  scale w := (n w.2).scale
  view i A j := (P.win.locker (e j)).c.comap
    ((P.actor.chart {n j with tray := m.tray i}).π A) ⊥

private lemma free (A w) : (direct P x v m n e t W).distErr A w = 0 :=
  dist_self _

end

private lemma direct_excursion
    {mask : Badges} {B : ℝ} {t' : Terrain l y} (b : U.Branch V)
    (dp : ∀ᶠ i in U.f, P.Pier (x i) (v i) (m i) (b.over i) e n)
    (wide : ∀ᶠ j in V.f, 1 ≤ e j)
    (sound : ∀ᶠ j in V.f, (n j).Sound ∧ m.tray (b.base j) = (n j).tray)
    (cl : Terrain.Climate V f t t') (tf : Terrain.Fits f t')
    (fits : ∀ᶠ j in V.f, Terrain.Fits f (t j))
    (checks : Agenda.Checks (P.film.patch t).agenda V
      (fun j => (m.tray (b.base j)).sigils) n.plan)
    (brief : Schedule.Briefing r b (fun j => (t j).sched) h u) (z : u ∈ Set.Icc B⁻¹ B) :
    ∃ c : Cruise P x v m y, c.Excursion q U mask f h r B t' := by
  let c := direct P x v m n e t b.over
  have g : Tendsto (fun w => w.2) (c.flat U).f V.f :=
    fun _ h => b.eventually_iff.mp h
  refine ⟨c, g.eventually wide, ?_, cl.pullFamily g, tf, g.eventually fits, ?_,
    ⟨_, ⟨brief.quotients.pos, ?_⟩, fun _ _ => z⟩, dp, ?_⟩
  · refine b.assemble.mp ?_
    refine sound.mono fun j hj => ?_
    change ({n j with tray := m.tray (b.base j)} : s.Record).Sound
    rw [hj.2]
    exact hj.1
  · intro N
    exact b.assemble.mp (checks N)
  · intro a ha s hs
    exact b.assemble.mp (brief.quotients.lim a ha hs)
  · intro A _ _
    refine tendsto_const_nhds.congr ?_
    intro w
    have := free P x v m n e t b.over A w
    simp only [c, this, zero_div]

private abbrev slice (b : U.Branch V) (D : UFrame I) : D.Branch (b.after D) :=
  ⟨b.base, b.over, b.back, .rfl⟩

private lemma again (b : U.Branch V) (d : Deck U) {p : J → Prop} (e : ∀ᶠ j in V.f, p j) :
    ∀ᶠ i in U.f, ∀ᶠ j in (b.after (d.epoch.inn i)).f, p j :=
  d.epoch.eventually_iff.mp (b.eventually_iff.mp e)

private lemma direct_refuels (b : U.Branch V) (hf : h ⊆ f)
    (season : Terrain.Season V f t)
    (wide : ∀ᶠ j in V.f, 1 ≤ e j)
    (brief : Schedule.Briefing r b (fun j => (t j).sched) h u)
    (rows : Terrain.Season.After f b t d.epoch)
    (dp : ∀ᶠ i in U.f, P.Pier (x i) (v i) (m i) (b.over i) e n)
    (sound : ∀ᶠ j in V.f, (n j).Sound ∧ m.tray (b.base j) = (n j).tray)
    (checks : ∀ᶠ i in U.f,
      Agenda.Checks (P.film.patch t).agenda (b.after (d.epoch.inn i))
        (fun j => (m.tray (b.base j)).sigils) n.plan) :
    Refuels P q x v d m h r := by
  obtain ⟨t',fit,c⟩ := season.limit
  obtain ⟨z,g,row⟩ := brief.epoch d.epoch
  obtain ⟨B,b₁,b₂⟩ : ∃ B, u < B ∧ u⁻¹ < B := exists_gt (max u u⁻¹) |>.imp
    fun _ => max_lt_iff.mp
  refine ⟨B, brief.pos.trans b₁, f, y,t',hf,fit, ?_⟩
  have : B⁻¹ < u := by simpa using one_div_lt_one_div_of_lt (inv_pos.mpr brief.pos) b₂
  intro D near
  filter_upwards [row, near.after c rows, d.epoch.eventually_iff.mp dp, again b d wide,
    again b d sound, again b d season.fits, checks,
    g.eventually (eventually_mem_set.mpr (Icc_mem_nhds this b₁))]
    with i r h dp w s f check z
  obtain ⟨_,mem,fit,c⟩ := h
  exact ⟨_, mem, direct_excursion (slice b _) dp w s c fit f check r z⟩

private lemma swap {A : T.Patch} {a b : I → Sigils}
    (h : Agenda.Checks A.agenda U a m.plan) (e : a =ᶠ[U.f] b) :
    Agenda.Checks A.agenda U b m.plan := by
  intro N
  filter_upwards [h N,e] with i hi eq
  exact fun _ w => hi _ (eq.symm ▸ w)

lemma tour_refuels [CableKit] (docks : P.Docks)
    (season : Terrain.Season V f t) (wide : ∀ᶠ j in V.f, 1 ≤ e j)
    {b : U.Branch V} {k : T.Cable (s.theme J)} {A : T.Patch}
    (xr : ∀ i, (x i).Ready) (hf : h ⊆ f)
    (d' : d.Under h) (ok : A.OK d m)
    (ent : Entertains x v b (P.actors J) (P.views e) k)
    (pass : k.Passage b d A (P.film.patch t))
    (brief : Schedule.Briefing r b (fun j => (t j).sched) h u)
    (rows : Terrain.Season.After f b t d.epoch) :
    Refuels P q x v d m h r := by
  have kw : k.Works b := ent.mono fun i hi => by
    obtain ⟨g,hg,p⟩ := hi
    rw [← hg]
    exact p.works
  have sy := d'.valid.sync_play b.playback
  obtain ⟨n,no,go⟩ := (CableKit.law _ _ _ _ _ _ _ kw sy pass ok).exists_lift
  have sound : ∀ᶠ j in V.f, (n j).Sound ∧ m.tray (b.base j) = (n j).tray := by
    filter_upwards [no.sound sy.right, b.tendsto.eventually ok.tray, no.tray] with j s e h
    exact ⟨s, e.trans ((sy.tray j).trans h.symm)⟩
  apply direct_refuels b hf season wide brief rows _ sound
  · filter_upwards [pass d (Finset.Subset.refl _) d'.nonempty, d.epoch.eventually_iff.mp go,
      ok.checks d (Finset.Subset.refl _) d'.nonempty, d.epoch.eventually_iff.mp ok.tray]
      with i pass go check eq
    exact swap (pass _ _ go check)
      ((b.tendsto_after _).eventually (eq.mono fun _ h => congrArg Tray.sigils h.symm))
  filter_upwards [ent,ok.sound d'.valid,(b.assemble (P := fun i j =>
    (n j).Sound ∧ m.tray i = (n j).tray)).mp sound,go,ok.tray] with i permit ms reach go tray
  obtain ⟨g,r,p⟩ := permit
  refine docks.tour g (xr _) p ⟨ms,reach,?_⟩
  change g.reel.On (m.tray i).sigils _ _
  rw [r,tray]
  exact go

lemma unit_refuels (docks : P.Docks)
    {d : Deck V} (season : Terrain.Season V f t) (wide : ∀ᶠ j in V.f, 1 ≤ e j)
    (d' : d.Under f) (ok : (P.film.patch t).OK d n)
    (rows : Terrain.Season.In f t d.epoch) :
    Refuels P q (P.actors J) (P.views e) d n f (fun j => (t j).sched) := by
  apply direct_refuels (.id V) (Finset.Subset.refl _) season wide
    (Schedule.Briefing.refl _ (.id V) _) rows.id (n := n)
  · exact (ok.sound d'.valid).mono fun _ h => docks.refl _ _ _ h
  · exact (ok.sound d'.valid).mono fun _ h => ⟨h, rfl⟩
  · filter_upwards [ok.checks d (Finset.Subset.refl _) d'.nonempty,
      d.epoch.eventually_iff.mp ok.tray] with i h t
    exact swap h (t.mono fun _ e => congrArg Tray.sigils e.symm)

end Cruise
end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
