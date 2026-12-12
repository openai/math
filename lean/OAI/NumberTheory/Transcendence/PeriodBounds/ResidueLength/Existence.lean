module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.EnergyLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.FiniteRealization
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CyclicLifts
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.BandSplitting
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Center
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CyclicCrossing
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.DigitInsertion
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.IteratedLimits
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Lighting an arena

Includes a higher-permutation strengthening, adapting `send_run`
(in RecenteringSystem) and `promises` in Schedule.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RecenteringSystem

open Mount OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped NNReal

variable [Digit] {B : RecenteringSystem} {A : Arena} (m : B.Mount A)

private theorem Mount.across
    {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
    (o : B.old X ⇝ B.old Y) (f : B.young X ⇝ B.young Y)
    (key : B.key X ⨟ o ⨷ f = o ⨷ f ⨟ B.key Y)
    (anc : ∀ t, run o (B.anc X t) = B.anc Y t)
    (tile : ∀ t, run f (B.gold X t) = B.gold Y t)
    (a : A X) (b : A Y) (h : run o (m.put a) = m.put b)
    (T : ℝ≥0) :
    run f (m.send T a) = m.send T b := by
  have g : B.g X ⨟ f ⨷ o = o ⨷ f ⨟ B.g Y := by
    unfold g
    rw [OAI.NumberTheory.Transcendence.Schanuel.Circuit.seq_assoc,
      show swapG ⨟ f ⨷ o = o ⨷ f ⨟ swapG by circuit,
      ← OAI.NumberTheory.Transcendence.Schanuel.Circuit.seq_assoc, key, OAI.NumberTheory.Transcendence.Schanuel.Circuit.seq_assoc]
  have ray : (B.r X).map (isometry_run (f ⨷ o)) = B.r Y := by
    refine Ray.ext fun s => ?_
    change run _ (B.r X s) = _
    rw [r_apply, run_par, tile, anc]
    rfl
  unfold send
  rw [← skim_gate _ _ o]
  dsimp +instances only [spore]
  rw [anc, y, y, ← Ray.flow_map _ (isometry_run (f ⨷ o)), ray]
  rw [z, z, ← run_seq, g, run_seq, run_par, h, tile]

private theorem Mount.flush [Arena.Facts] {X : Type} [Alphabet X] [AddCommGroup X]
    (s T : ℝ≥0) (h : T ≤ s) (x : A X) (hx : Arena.Caps 0 T x) :
    (r B X).flow s (m.z T x) = m.send T x ⊠ B.anc X (T - (s : ℝ)) := by
  obtain ⟨u, rfl⟩ := exists_add_of_le h
  rw [Ray.flow_add, ← y, m.split hx, m.send_caps hx]
  rw [r, Ray.flow_pack, idle_flow, NNReal.coe_add,
    ← ancLine_apply, ← ancLine_apply, ← Line.shift_neg, Line.shift_line, zero_add,
    sub_add_eq_sub_sub, sub_self, zero_sub]

end OAI.NumberTheory.Transcendence.PeriodBounds.RecenteringSystem

namespace OAI.NumberTheory.Transcendence.PeriodBounds.DoubleCast

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Reel SurfaceEnergy
open scoped Alphabet

variable [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy]
  {X : Type} [Alphabet X]
  {A : Arena} {G : Glow A}
  (s : G.Season F (Dome F.C F.Bin))

private def extend : G.Season F (Dome F.C F.Bin) where
  L := roll dbl s.L
  large := by
    apply le_antisymm _ (s.large.ge.trans (map_mono le_roll))
    refine tendsto_atTop.2 fun b =>
      roll_induction ((show Tendsto _ _ _ from s.large.le).eventually (eventually_ge_atTop b))
        (.of_forall fun _ h => h.trans (Nat.le_succ _))

private theorem extend_play {x : G X} {a} (ha : s.Plays x a)
    (step : ∀ᶠ c in (extend s).L, a (dbl c) = dup (a c)) :
    (extend s).Plays x a := by
  apply roll_tendsto ha
  filter_upwards [step] with c hc
  rw [hc]
  exact dup_dist _ _

variable [Fact (FlagTests.FlagTemplateLaws F.C)]

private theorem extend_promises [SweepEstimates.{1,1}]
    [∀ R, PureSpace (Dome F.C F.Bin R)]
    (w : G.Schedule F (Dome F.C F.Bin) F.sheet)
    (gy : ∀ X [Alphabet X], PureSpace (G X)) :
    (extend w.season).FiniteCompatibility F.sheet := by
  have old := w.promises gy
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Y _
    have := gy Y
    have : Nonempty (G Y) := ⟨G.tile Y 0⟩
    apply Picture.develop (fun _ => F.unit_pos _) ⟨_, (extend w.season).large.le⟩
    · intro x y
      exact roll_tendsto (old.dist_act x y) (.of_forall fun _ => dup_dist _ _)
    · intro x ε he
      exact roll_induction ((old.picture Y).near x he)
        (.of_forall fun c h y => (dup_dist (c.act y) (c.act x)).le.trans (h y))
    · intro p
      apply extend_play
      · apply w.transfer (w.shade p)
        filter_upwards [w.stable (p.shade id), p.eventually_shade w.stable] with i a b
        rw [a, b]
        rfl
      · obtain ⟨j⟩ := (F.u : Filter F.J).nonempty_of_neBot
        exact .of_forall fun c => (p.map_shade dupW
          (r := √2) (fun x y => dist_tick (A := track (F.fresh Y) j) (Nat.zero_le _) x y)
          c.act).symm
  · intro Y _ t ht
    exact extend_play _ (old.tile Y ht)
      (.of_forall fun _ => (F.next_flask _ _ _ _).symm)
  · intro Y Z _ _ e x a ha
    refine TracksLimit.trans (extend_play _ (old.gate e (w.season.plays_act x))
      (.of_forall fun _ => dup_map ..)) (fun _ => F.unit_pos _) ?_
    simp_rw [dist_run]
    exact ha
  · intro Y Z _ _ x y a b ha hb
    refine TracksLimit.trans (extend_play _
      (old.prod (w.season.plays_act x) (w.season.plays_act y))
      (.of_forall fun _ => dup_zip ..)) (fun _ => F.unit_pos _) ?_
    simp_rw [dist_run]
    have h := Tendsto.add ha hb
    rw [add_zero] at h
    refine squeeze_zero (fun c => div_nonneg dist_nonneg (F.unit_pos _).le) (fun c => ?_) h
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_pack_le ..) (F.unit_pos _).le

end OAI.NumberTheory.Transcendence.PeriodBounds.DoubleCast

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

open DoubleCast

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT SurfaceEnergy
open scoped Alphabet NNReal

open Filter

variable [OriginalSpaceLaws] [Digit]
  (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]

private theorem coCast {A : Arena} (p : F.ShiftRealization A) :
    F.CompatibleCasts p (extend p.schedule.season) := by
  let w := p.schedule
  refine ⟨w.pool.map w.cast, rfl, ?_, ?_, ?_⟩
  · exact eventually_map.mpr (.of_forall fun _ => rfl)
  · rw [map_map]
    exact w.large_pool
  · intro X _ x a ha
    refine tendsto_map'_iff.mpr (((IteratedLimit.error ha).comp w.large_pool.le).congr' ?_)
    filter_upwards [w.stable x] with i hi
    dsimp only [Function.comp_apply]
    rw [hi]
    rfl

private theorem higher {A : Arena} (p : F.ShiftRealization A)
    {X Y : Type} [Alphabet X] [Alphabet Y]
    (g : F.fresh X ⇝ F.fresh Y) (w : ∀ n, F.page n X ⇝ F.page n Y)
    (ok : ∀ᶠ n in atTop, ∀ᶠ j in F.u, w n = F.hatch (g.g n) j)
    (x : p.G X) (y : p.G Y) (h : run g (p.showIn X x) = p.showIn Y y)
    (a : ∀ c : p.G.Cast F (Dome F.C F.Bin), Dome F.C F.Bin (F.page c.n X))
    (ha : (extend p.schedule.season).Plays x a) :
    (extend p.schedule.season).Plays y (fun c => run (w c.n) (a c)) := by
  refine TracksLimit.trans (a := fun c : p.G.Cast F (Dome F.C F.Bin) => run (w c.n) (c.act x)) ?_
    (fun _ => F.unit_pos _) ?_
  · have k := ((F.washes (p.showIn X x)).run g).error
    rw [h] at k
    apply extend_play
    swap
    · exact ((show Tendsto _ _ _ from (extend p.schedule.season).large.le).eventually
        (dup_gate g ok)).mono fun c e => e (c.act x)
    apply p.schedule.transfer k
    have t : Tendsto Prod.snd p.schedule.pool F.pool2 := p.schedule.large_pool.le
    have ht : ∀ᶠ i in F.pool2, w i.1 = F.hatch (g.g i.1) i.2 :=
      mem_curry_iff.mpr ok
    filter_upwards [p.schedule.stable x, p.schedule.stable y, t.eventually ht] with i b c e
    rw [b, c, ← e]
    rfl
  · simp_rw [dist_run]
    exact ha

variable [Crossing.Claims] [Arena.Facts] (r : F.Registry)

local instance : ∀ A, DiskSpace (F.duplex.Late A) :=
  fun (A : Reel F.sea.Reg) => inferInstanceAs (DiskSpace (F.room A))

private def kindling : F.ShiftRealization r.A where
  G := (F.mount r.toRecord).glow F.clasp
  showIn X _ := F.clasp.strap.iso _ X
  inside _ _ := Wrap.wMap_val
  tensor _ _ := rfl
  perm _ _ := rfl
  heat X _ {t} ht := by
    change F.tile X 0 t.toNNReal = _
    rw [Real.coe_toNNReal _ ht]

variable [SweepEstimates.{1,1}] [Charge.{1}]

attribute [local instance] Registry.fold

private theorem live :
    ∃ p : F.SynchronizedShift r.A, F.ShiftCompatibility r p := by
  have ne : ∀ A, Nonempty (F.duplex.Late A) :=
    fun (A : Reel F.sea.Reg) => inferInstanceAs (Nonempty (F.room A))
  have pure : ∀ A, PureSpace (F.duplex.Late A) :=
    fun (A : Reel F.sea.Reg) => inferInstanceAs (PureSpace (F.room A))
  let i := F.kindling r
  refine ⟨{
    toShiftRealization := i
    w := (F.mount r.toRecord).stream F.clasp
    sync := fun {X} _ _ n => F.syncStamp X n r
    season := extend i.schedule.season
    promises := extend_promises i.schedule ((F.mount r.toRecord).pure_young F.clasp)
    exact_play := fun x a h => extend_play _ (i.exact_play x a h)
      (.of_forall fun _ => dup_paint _ _ h _)
  }, ?_⟩
  exact {
    across := (F.mount r.toRecord).across
    higher := higher F i
    split := by
      intros X _ _ s T h x hx
      have e : Backdraft.cold F X = F.duplex.r X := Ray.ext fun _ => rfl
      rw [e]
      exact (F.mount r.toRecord).flush s T h x hx
    ride := coCast F i
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

namespace OAI.NumberTheory.Transcendence.PeriodBounds

public theorem GlobalRecentering.of_prerequisites [OriginalSpaceLaws] [Crossing.Claims] [Arena.Facts]
    [SurfaceEnergy.SweepEstimates.{1,1}] [SurfaceEnergy.Charge.{1}] : GlobalRecentering where
  imprint F := fun r => F.live r

end OAI.NumberTheory.Transcendence.PeriodBounds

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FiniteBottom

open OAI.NumberTheory.Transcendence.Schanuel.Circuit SurfaceEnergy
open scoped Alphabet

section

variable [GlobalRecentering] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]

private def dup {X : Type} [Alphabet X] (b : Dome F.C F.Bin (F.page 0 X)) :
    ∀ n, Dome F.C F.Bin (F.page n X)
  | 0 => b
  | n+1 => run (F.nextG n X) (dup b n ⊠ dup b n)

private theorem details [Arena.Facts] [CyclicCoordinates.Claims] : Details F where
  shift {X} _ _ _ _ _ _ _ _ _ h a t := by
    have := F.ink.w.fisc.old X
    have : Nonempty (F.A X) := ⟨F.A.anchor _ 0⟩
    simpa [Function.comp_def] using Spring.scale
      (F.A.wMap_shift t) (r := 1) (fun _ _ => by simp) h a
  bands {_} _ {_ _ _} p {_} _ _ e {T _ _} al ah := by
    intro d
    have v : d ≤ _ := F.ink.w.send_run_bands p e al.1 al.2 ah.1 ah.2
    refine ⟨v, fun ht _ => ?_⟩
    have ht' : 0 < (T:ℝ) := ht
    rw [div_mul_eq_div_div]
    refine div_le_div_of_nonneg_right ((div_le_iff₀ ht').mpr ?_) (Real.sqrt_nonneg _)
    exact v.trans_eq (by ring)
  literal {X} _ b := by
    obtain ⟨p,hp⟩ := ThermalInput.paint_through_zero (F := F) (A := F.fresh X) rfl
      (fun n _ => dup F b n) (dist b (Dome.o _ _ _))
      (Filter.Eventually.of_forall fun _ => le_rfl)
      (fun _ => Filter.Eventually.of_forall fun _ => rfl)
    obtain ⟨x,rfl⟩ := (F.ink.showIn X).surjective p
    exact ⟨_, x, rfl, fun _ => rfl, hp, F.ink.exact_play x _ hp⟩

end

public theorem TheoremStatement.of_prerequisites
    [GlobalRecentering] [Arena.Facts] [CyclicCoordinates.Claims] : TheoremStatement :=
  ⟨inferInstance, inferInstance, fun F => details F⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.FiniteBottom
