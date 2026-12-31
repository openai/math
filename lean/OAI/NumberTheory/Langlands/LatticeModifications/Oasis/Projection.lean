module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Gate
import OAI.NumberTheory.Langlands.LatticeModifications.Upgrade
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sight.Latch

/-!
# Running actual careers
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Almanac Supply Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] {o : Outpost B}
  {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}

open Cuisine.Tide

omit [GenericKit] in
private lemma stock {T : Theme I} {f : Face} {m : T.Records} {d : Deck U}
    (e : m.decks d f) (n : f.Nonempty) :
    (m.station U f).Retune ∧
      (∀ q, f.White q → ∃ k : Sticker I, k.fare = q ∧ k.Focal (m.station U f)) := by
  refine ⟨⟨?_, e.wellStocked.1,n,PIT.Station.byAddress_spare _ rfl⟩,?_⟩
  · filter_upwards [e.kit,e.valid.tuned e.covers] with i a b
    change (m.roster.kit i).Tuned f
    rwa [a]
  · intro q w
    obtain ⟨_,_,k⟩ := Crest.gilt_exists e.valid e.nonempty e.covers n 5 w
    exact ⟨_,rfl,Crest.focal_shift k.focal rfl rfl e.kit.symm rfl rfl id⟩

variable [VelocityKit.{0}] [Serre.Available.{0}]
  {D : Daylight S} {R : Rig s o l} {x : Slab o l a U} {f : Face} {W : I → ℝ}

namespace Hardware

local notation "K" => R.crew x f W
variable (h : Hardware D R)
include h

lemma price {t : Buoy I B.N.op} {c} :
    Billable K t c ↔
      Tendsto (fun i => ((R.plate.film.years W) i).rank (t.aux i) * (K).st.unit t.mark i)
        U.f (𝓝 c) := by
  refine tendsto_congr' (.of_forall fun i => ?_)
  exact congrArg (· * _) (h.keyed.shiny.rank (t.aux i)).symm

variable (meter : x.Meter (B.fuel S)) (glow : Primed U (R.button W) (fun _ => S.clock.totalDim) f x.m)
include meter glow

lemma runs : (K).Runs := by
  obtain ⟨_,g⟩ := glow.age
  refine ⟨⟨_,g.decks.growing⟩, h.ready,g.sound, .of_forall fun _ => h.keyed,?_,?_⟩
  · intro k a
    filter_upwards [meter a.toLit] with i e
    have p := (B.fuel S).ribbon_pos ((K).word k i)
    exact ⟨e.symm ▸ mul_pos p (Terrain.unit_pos ..),p⟩
  · intro t a
    obtain ⟨_,_,k⟩ := Buoy.Valid.swell a glow
    exact ⟨_,h.price.mpr k⟩

lemma play (r : Running U W) (d : x.m.decks x.d f) :
    ReadyToPlay R x f W := by
  have runs := h.runs meter glow
  obtain ⟨_,g⟩ := glow.age
  obtain ⟨t,p⟩ := stock d g.nonempty
  refine ⟨{g with decks := d},runs,t,p _,?_,?_⟩
  · intro k a
    let X := fun i => G.aux (1 / (K).st.unit k.mark i)
    have q : Billable K ⟨k,X⟩ 1 := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [runs.pos k a] with i pi
      exact ((congrArg (· * _) (h.ready.on.aux (one_div_pos.mpr pi.1).le)).trans
        (div_mul_cancel₀ _ pi.1.ne')).symm
    exact ⟨X, (buoy_valid glow a (h.price.mp q)).1,q⟩
  intro b c bv q
  let z := (K).radio b
  have rz : ∀ᶠ i in U.f, (z i).Framed := by
    filter_upwards [bv.focal.allowed.valid,bv.focal.plain,g.sound]
      with i sub pl sd using ⟨h.ready,h.keyed,sd,h.written _ sd,sub,pl⟩
  refine ⟨r.mono (fun _ w => zero_lt_one.trans_le w),
    r.mono (fun _ w => h.exposes _ _ _ _ w),
    rz.mono (fun i fi => (z i).shot.feed_epic fi.barrel_epic),
    ⟨bv.holds, rz.mono (fun _ fi => fi.on),
      .of_forall fun _ => Terrain.unit_pos ..,?_⟩⟩
  refine q.congr' ?_
  filter_upwards [meter bv.focal.toLit] with i e
  erw [e,Sight.factor]
  exact (mul_comm ..).trans ((mul_assoc ..).trans ((mul_left_comm ..).trans rfl))

end Hardware

variable {g : Dial l a}

lemma Hardware.festival
    (h : Hardware D R) (lic : x.Licensed D R.ask g) (meter : x.Meter (B.fuel S))
    (r : Running U W)
    (rd : Ready U (R.button W) (fun _ => S.clock.totalDim) g.pair x.m) :
    Festival R x g W := by
  obtain ⟨F,uf,_⟩ := lic.pass.under
  have d : x.m.decks x.d g.pair.face :=
    ⟨uf.valid, uf.nonempty, lic.pass.covers, lic.ok.tray⟩
  refine ⟨r,rd,?_⟩
  rintro f (rfl | rfl | rfl)
  · exact h.play meter rd.xy r d
  · exact h.play meter rd.l r (d.subface Finset.subset_union_left)
  · exact h.play meter rd.r r (d.subface Finset.subset_union_right)

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
