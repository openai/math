module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Excursion
import OAI.NumberTheory.Langlands.BranchPlay

/-!
# Slicing a tour with prescribed currency

Variant of the tour lemma of `../Trip`: expose the exact pixel
exchange factor in each slice, with its convergence. (Some short parts
repeated or adapted to avoid changing high-dependency modules.)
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
  {e : J → ℝ} {t : J → Terrain l y} {f : Face}
  {q : Fuel} {r : I → Schedule S.clock} {u : ℝ}

namespace Cruise
namespace Boarding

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

/-- Exact exchange certification for a slice of a tour. -/
structure Boarded (c : Cruise P x v m y) (q : Fuel) (U : UFrame I) (mask : Badges)
    (f : Face) (r : I → Schedule S.clock) (B : ℝ) (t' : Terrain l y) (z : ℝ) : Prop
    extends c.Excursion q U mask f f r B t' where
  within : z ∈ Set.Icc B⁻¹ B
  price : Schedule.Quotients r (U.bindFst c.W) c.targetSched f (fun _ => z)

private lemma direct_excursion
    {mask : Badges} {B : ℝ} {t' : Terrain l y} (b : U.Branch V)
    (dp : ∀ᶠ i in U.f, P.Pier (x i) (v i) (m i) (b.over i) e n)
    (wide : ∀ᶠ j in V.f, 1 ≤ e j)
    (sound : ∀ᶠ j in V.f, (n j).Sound ∧ m.tray (b.base j) = (n j).tray)
    (cl : Terrain.Climate V f t t') (tf : Terrain.Fits f t')
    (fits : ∀ᶠ j in V.f, Terrain.Fits f (t j))
    (checks : Agenda.Checks (P.film.patch t).agenda V
      (fun j => (m.tray (b.base j)).sigils) n.plan)
    (brief : Schedule.Briefing r b (fun j => (t j).sched) f u) (z : u ∈ Set.Icc B⁻¹ B) :
    ∃ c : Cruise P x v m y, Boarded c q U mask f r B t' u := by
  let c := direct P x v m n e t b.over
  have g : Tendsto (fun w => w.2) (c.flat U).f V.f :=
    fun _ h => b.eventually_iff.mp h
  have quotes : Schedule.Quotients r (U.bindFst c.W) c.targetSched f (fun _ => u) := by
    refine ⟨brief.quotients.pos, ?_⟩
    intro a ha s hs
    exact b.assemble.mp (brief.quotients.lim a ha hs)
  refine ⟨c, ⟨g.eventually wide, ?_, cl.pullFamily g, tf, g.eventually fits, ?_,
    ⟨_, quotes, fun _ _ => z⟩, dp, ?_⟩, z, quotes⟩
  · refine b.assemble.mp ?_
    refine sound.mono fun j hj => ?_
    change ({n j with tray := m.tray (b.base j)} : s.Record).Sound
    rw [hj.2]
    exact hj.1
  · intro N
    exact b.assemble.mp (checks N)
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

private lemma swap {A : T.Patch} {a b : I → Sigils}
    (h : Agenda.Checks A.agenda U a m.plan) (e : a =ᶠ[U.f] b) :
    Agenda.Checks A.agenda U b m.plan := by
  intro N
  filter_upwards [h N,e] with i hi eq
  exact fun _ w => hi _ (eq.symm ▸ w)

lemma slices [CableKit] (docks : P.Docks)
    (fits : ∀ᶠ j in V.f, Terrain.Fits f (t j))
    (wide : ∀ᶠ j in V.f, 1 ≤ e j)
    {b : U.Branch V} {k : T.Cable (s.theme J)} {A : T.Patch}
    (xr : ∀ i, (x i).Ready)
    (d' : d.Under f) (ok : A.OK d m)
    (ent : Entertains x v b (P.actors J) (P.views e) k)
    (pass : k.Passage b d A (P.film.patch t))
    (brief : Schedule.Briefing r b (fun j => (t j).sched) f u)
    {B : ℝ} (base : u ∈ Set.Ioo B⁻¹ B) :
    ∃ z : I → ℝ, Tendsto z U.f (𝓝 u) ∧ ∀ᶠ i in U.f, ∀ t',
      Terrain.Fits f t' → Terrain.Climate (b.after (d.epoch.inn i)) f t t' →
      ∃ c : Cruise P x v m y, Boarded c q (d.epoch.inn i) (d.tray i).badges f r B t' (z i) := by
  have kw : k.Works b := ent.mono fun i hi => by
    obtain ⟨g,hg,p⟩ := hi
    rw [← hg]
    exact p.works
  have sy := d'.valid.sync_play b.playback
  obtain ⟨n,no,go⟩ := (CableKit.law _ _ _ _ _ _ _ kw sy pass ok).exists_lift
  have sound : ∀ᶠ j in V.f, (n j).Sound ∧ m.tray (b.base j) = (n j).tray := by
    filter_upwards [no.sound sy.right, b.tendsto.eventually ok.tray, no.tray] with j s e h
    exact ⟨s, e.trans ((sy.tray j).trans h.symm)⟩

  have dp : ∀ᶠ i in U.f, P.Pier (x i) (v i) (m i) (b.over i) e n := by
    filter_upwards [ent, ok.sound d'.valid, (b.assemble (P := fun i j =>
      (n j).Sound ∧ m.tray i = (n j).tray)).mp sound, go, ok.tray] with i permit ms reach go tray
    obtain ⟨g,r,p⟩ := permit
    refine docks.tour g (xr _) p ⟨ms,reach,?_⟩
    change g.reel.On (m.tray i).sigils _ _
    rw [r,tray]
    exact go
  obtain ⟨z, tz, budget⟩ := brief.epoch d.epoch
  refine ⟨z, tz, ?_⟩
  filter_upwards [d.epoch.eventually_iff.mp dp, again b d wide, again b d sound, again b d fits,
    budget, tz.eventually (eventually_mem_set.mpr (Icc_mem_nhds base.1 base.2)),
    pass d (Finset.Subset.refl _) d'.nonempty, d.epoch.eventually_iff.mp go,
    ok.checks d (Finset.Subset.refl _) d'.nonempty, d.epoch.eventually_iff.mp ok.tray]
    with i pier wide sound fits brief zlo pass go checks tray t' fit climate
  refine direct_excursion (slice b _) pier wide sound climate fit fits ?_ brief zlo
  exact swap (pass _ _ go checks)
    ((b.tendsto_after _).eventually (tray.mono fun _ h => congrArg Tray.sigils h.symm))

section
variable (P x v m d t f q r u)

/-- Boarded cruises for the slices used to heat a year. These suffice
even without a tour between the costumes. -/
def Sliced (b : U.Branch V) : Prop :=
  ∀ B : ℝ, u ∈ Set.Ioo B⁻¹ B →
    ∃ z : I → ℝ, Tendsto z U.f (𝓝 u) ∧ ∀ᶠ i in U.f, ∀ t',
      Terrain.Fits f t' → Terrain.Climate (b.after (d.epoch.inn i)) f t t' →
      ∃ c : Cruise P x v m y, Boarded c q (d.epoch.inn i) (d.tray i).badges f r B t' (z i)

end

/-- Staying at the physical plate. No tour required. -/
lemma Sliced.stay (docks : P.Docks)
    {t : I → Terrain l y} {e : I → ℝ} {m : (s.theme I).Records}
    (h : d.Under f) (ok : (P.film.patch t).OK d m)
    (fits : ∀ᶠ j in U.f, Terrain.Fits f (t j)) (wide : ∀ᶠ j in U.f, 1 ≤ e j) :
    Sliced P (P.actors I) (P.views e) m d t f q (fun j => (t j).sched)
      1 (.id U) := by
  intro B base
  refine ⟨fun _ => 1, tendsto_const_nhds, ?_⟩
  filter_upwards [d.epoch.eventually_iff.mp fits, d.epoch.eventually_iff.mp wide,
    d.epoch.eventually_iff.mp (ok.sound h.valid), d.epoch.eventually_iff.mp ok.tray,
    ok.checks d (Finset.Subset.refl _) h.nonempty]
    with i fits wide sound tray checks t' fit cl
  have tend := (UFrame.Branch.id U).tendsto_after (d.epoch.inn i)
  refine direct_excursion (n := m) (e := e) (slice (.id U) _)
    (sound.mono fun j hj => docks.refl j e m hj) (tend.eventually wide)
    ((tend.eventually sound).mono fun j hj => ⟨hj,rfl⟩) cl fit (tend.eventually fits) ?_
    (.refl ..) ⟨base.1.le,base.2.le⟩
  have checks' := swap checks (tray.mono fun _ e => congrArg Tray.sigils e.symm)
  intro v
  exact tend.eventually (checks' v)

end Boarding
end Cruise
end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
