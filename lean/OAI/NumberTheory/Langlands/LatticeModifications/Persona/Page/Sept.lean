module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Page.Treat
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Coke

/-! Satellite stack and home stack eligibility -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona.Page

open Supply PIT Cuisine Quest Iris Lander Author Clearance Stamen
open ArithmeticShtukas Latitude Mountain
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Lander.Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {V : Vox R p C} {x : Lander.Tape P V}
    {I : Type} {U : UFrame I} {b : Album x U}
    {a : Persona b y} [Serre.Available.{0}]
variable {d : Dealer S} {D : Domain S.clock} {o : Thermo a.twin} {bid : Bid}
  {τ : Mountain.Task (Worth.Mask S)} {δ : ℝ} {v : ℚ} (t : a.Page d D o bid τ δ v)
include t
variable (k : a.Kitchen d)


variable {h : Cache.Perch b.run.years U a.twin.fx a.twin.fy a.m} (lay : h.Valid U)

open Cache Trolley Emission.Years


abbrev kettle (o : Thermo a.twin) (h : Cache.Perch b.run.years U a.twin.fx a.twin.fy a.m)
    (τ : Mountain.Task (Worth.Mask S)) :=
  o.trolley h (a.grant τ) τ 0

abbrev header (a : Persona b y) := a.m.mark a.twin.face

lemma satellite : o.Satellite h τ 0 :=
  ⟨fuel_ready _, by rw [Thermo.moon,t.label,neg_zero,Beam.width,zero_smul]; rfl⟩

lemma hotX (z : h.seed) (i : h.tX.Packet)
    (q : Target o (z.grain.width+i.val.tag.width)) :
    (kettle o h τ).HotX z i := by
  obtain ⟨w,b,-⟩ := t.crust q
  refine ⟨⟨w,?_⟩,fun c hc =>
    (t.weather.ready.x.val t.weather.ready.C ⟨c,hc⟩).trans_le (b c)⟩
  rw [t.weather.ready.hub_left]
  change (o.strait τ.a).bound < _
  rw [o.strait_bound]
  exact Rat.cast_lt.mpr (t.hot b)

include k

omit t in
lemma stamp : Final (station a.cab) (header a) :=
  Stamen.stamp k.ready.xy.age.choose_spec.decks

include lay

omit t in
lemma at_pair : h.ValidAt b.run.buttons (fun _ => S.clock.totalDim) :=
  ⟨lay,k.ready.l.age,k.ready.r.age⟩

lemma swellX (z : h.seed) (i : h.tX.Packet)
    (q : Target o (z.grain.width+i.val.tag.width)) :
    ∃ c u, Swell (b.run.years.machine a.m) ((station a.cab).onSlots {a.site.s.x})
      (z.grain.width+i.val.tag.width) (wx h z i)
      u (Slots.markers (header a) {a.site.s.x}) c :=
  ⟨_,_, lane t.graft k.playing.good.left (stamp k)
    (stack_swell (at_pair k lay).gx z.grown i (t.crust q).1)⟩

structure Black (o : Thermo a.twin) (τ : Mountain.Task (Worth.Mask S)) (v : ℚ)
    (j : h.tY.Packet) : Prop where
  width : j.val.tag.width = o.Y.width v
  one : h.tY.rank j = 1
  fuel : Coal (b.run.years.machine a.m) ((station a.cab).onSlots {a.site.s.y})
    (Slots.markers (header a) {a.site.s.y}) (o.Y.width v) 1 ((kettle o h τ).wy j)

lemma black : ∃ j : h.tY.Packet, Black o τ v j := by
  have g := (at_pair k lay).gy
  obtain ⟨j,w,r,A,⟨l⟩,p⟩ := coke g t.right.1
  let c := kettle o h τ
  have aw : c.sat.width + j.val.tag.width = o.Y.width v :=
    (zero_add _).trans w
  have grown : h.hedgeY.Grown c.sat := fuel_grown _ t.satellite.1
  have s := stack_swell g grown j (aw.symm ▸ t.right.1)
  have q : rank ((h.ey.stage U).machine a.m) U c.sat.box = 1 := fuel_rank ..
  rw [aw,q,r,one_mul] at s
  exact ⟨j,w,r,labeled (lane t.graft.symm k.playing.good.right (stamp k) s)
    l (.of_forall p)⟩

variable {j : h.tY.Packet} (bl : Black o τ v j)
include bl

omit k lay in
lemma hotY : (kettle o h τ).HotY j := by
  have e := t.weather.ready.open_right t.ok.1.1 t.high
  change Cache.Open _ ((0:Aglet I).width + j.val.tag.width)
  rw [bl.width, (t.satellite (h := h)).2]
  exact e

omit k lay in
lemma issued [MintLaw] :
    (kettle o h τ).rack.T j ∈ (o.gift h (a.grant τ) τ).T v :=
  Thermo.mem_T t.high t.satellite ((o.tunedY ..).mpr ⟨bl.one,bl.width⟩)

open Bench Sweep

lemma warm [Haul.Ready] [ShadeTools] (w : k.heat.setting.Watts) :
    let c := kettle o h τ
    ∃ hj : Stamen.Fits U a.cab.bare.lamp (c.wy j),
      ∃ f : Bulb (wick k.heat hj),
        Thread.wt f.lamp = 1 ∧ Thread.wt f.dress = (a.grant τ).rate ∧
        ∀ z i, Target o (z.grain.width+i.val.tag.width) →
          ∀ n ∈ P.win.slits b.W U,
            Warm w f (2 ^ o.d * bid.damage δ) n (wx h z i)
              (c.recipe.k (c.label z i j) _ τ.mask) := by
  intro c
  obtain ⟨_,f,l,r,p⟩ := t.treat k (stamp k) bl.fuel w
  refine ⟨_,f,l,r.trans (inv_inv _),fun z i q n hn => ?_⟩
  obtain ⟨_,_,sw⟩ := t.swellX k lay z i q
  have e : c.moon.width + j.val.tag.width = o.Y.width v := (zero_add _).trans bl.width
  rw [Trolley.label,e]
  exact p _ hn _ q sw

end OAI.NumberTheory.Langlands.LatticeModifications.Persona.Page
