module

public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
public import OAI.NumberTheory.Langlands.Settlement
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Well.Flash
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Book
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Contact

@[expose] public section

set_option autoImplicit false

noncomputable section

/-!
# Static load carried by a focal sticker

Slot widths are carried (with asymptotically zero overhead) by the
paying badges, all on one lane, frozen on deck epochs.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter _root_.Topology Supply Stereo PIT

namespace Badges

variable {A : Badges} {f : Face}

def load (A : Badges) : ℝ := ∑ b ∈ A, (b.q : ℝ)

lemma width_real (A : Badges) (c : Col) :
    (A.width c : ℝ) = ∑ b ∈ A, if b.col = c then b.chip.width else 0 := by
  simp [width,Badge.width,apply_ite (Rat.cast : ℚ → ℝ)]

lemma width_le_load (A : Badges) (c : Col) : (A.width c : ℝ) ≤ A.load := by
  rw [width_real]
  exact Finset.sum_le_sum fun b _ => by
    split
    · exact le_refl _
    · exact Rat.cast_nonneg.mpr b.pos.le

lemma load_eq (h : A.face ⊆ f) : A.load = ∑ c ∈ f, (A.width c : ℝ) := by
  simp only [width_real]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b hb => by
    rw [Finset.sum_ite_eq, ite_eq_left (h (Finset.mem_image.mpr ⟨b,hb,rfl⟩))]
    rfl

lemma col_of_width_pos {c} (h : 0 < A.width c) : ∃ b ∈ A, b.col = c := by
  by_contra! n
  exact h.ne' (Finset.sum_eq_zero fun b hb => ite_eq_right (n b hb))

lemma slots_of_width {x} (hx : f.White x) (h : A.face ⊆ f) (le : x ≤ A.width) :
    A.slots = f.slots := by
  refine Finset.Subset.antisymm ?_ ?_
  · intro j hj
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_image.mpr ⟨_, h (Finset.mem_image.mpr ⟨b,hb,rfl⟩), rfl⟩
  · intro j hj
    obtain ⟨k,hk⟩ := hx.positive j hj
    obtain ⟨b,hb,e⟩ := col_of_width_pos (hk.trans_le (le _))
    exact Finset.mem_image.mpr ⟨b,hb,congrArg Prod.fst e⟩

end Badges

lemma Supply.Token.pay_exp_lt_one (t : Token) : t.pay.exp < 1 := by
  unfold Supply.Token.pay
  exact (Request.expo _).property.2

lemma Supply.Tokens.pay_exp_lt_one {A : Tokens} {b} (h : b ∈ A.pay) : b.exp < 1 := by
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h
  exact Token.pay_exp_lt_one _

abbrev Stereo.Sticker.toll {I : Type} (k : Sticker I) (i) := (k.bag i).pay

namespace Oasis

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {D : Daylight S} {g : Dial l a}
  {I : Type} {U : UFrame I} {s : Script} {ask : Terrain l (fun _ => a) → s.Request}
  {x : Well l a U s}

lemma Well.Licensed.valid (h : x.Licensed D ask g) : x.d.Valid :=
  let ⟨_,v,_⟩ := h.pass.under
  v.valid

def capacity (f : Face) (w : Qty) : ℝ := (∑ c ∈ f, (w c : ℝ)) + 1

structure Well.Dispatch (x : Well l a U s) (k : Sticker I) (f : Face) (i : I) : Prop where
  badges : k.toll i ⊆ (x.d.tray i).badges
  frame : Terrain.On (x.d.epoch.inn i) f (k.toll i) x.zoom
  slots : (k.toll i).slots = f.slots
  bill : k.fare ≤ (k.toll i).width
  load : (k.toll i).load ≤ capacity f k.fare
  lane {b} : b ∈ k.toll i → b.lane = (k.mark i).addr.lane
  ticket : ∀ᶠ n in (x.d.epoch.inn i).f, (k.toll i).withZoom (x.zoom n) = k.word x.m.tray n

namespace Well.Licensed
variable (h : x.Licensed D ask g) {f : Face} {k : Sticker I}
  (hk : k.Focal (x.m.station U f))
include h hk

lemma baggage : ∀ᶠ i in U.f, k.bag i ⊆ (x.d.tray i).kit.tokens := by
  filter_upwards [h.ok.tray,hk.allowed.valid] with i e p
  rw [← e]; exact p

lemma freeze : x.d.epoch.Frozen k.bag :=
  h.valid.freeze (h.baggage hk)

lemma tolls (c : Col) : Tendsto (fun i => ((k.toll i).width c : ℝ)) U.f (𝓝 (k.fare c)) :=
  h.valid.pay ((h.baggage hk).and hk.plain) c
    (Rat.continuous_coe_real.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp (hk.width.to_approach rfl).tendsto c))

lemma dispatch : ∀ᶠ i in U.f, x.Dispatch k f i := by
  have bound := (tendsto_finsetSum f (fun c _ => h.tolls hk c)).eventually
    (gt_mem_nhds (lt_add_one _))
  filter_upwards [h.baggage hk,hk.plain,hk.allowed.fits,hk.width.current,hk.width.le,bound,
    hk.same,h.valid.race,h.freeze hk,x.d.epoch.eventually_iff.mp h.ok.tray]
    with i sub pl fit cur le lt eq race fixed tr
  have badges := pl.badges (h.valid.tray_names i) sub
  have face := pl.face fit cur
  have bill := le.trans pl.lower
  refine ⟨badges, ⟨face, race.flight.mono badges⟩, Badges.slots_of_width hk.white face bill, bill,
    ?_, ?_, ?_⟩
  · rw [Badges.load_eq face]
    exact lt.le
  · intro b hb
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
    rw [Token.pay_lane]
    rcases eq t ht with e | e
    · rw [e]
    · exact e.1
  · filter_upwards [fixed,tr] with n e w
    unfold Sticker.word
    rw [e,w,pl.base]

end Well.Licensed
end Oasis
end OAI.NumberTheory.Langlands.LatticeModifications

/-!
# Convergence of dial approvals and prices
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter _root_.Topology

lemma ClockData.Spans.eventually_color {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    {p l t w} (h : c.Spans p l t w) : ∀ᶠ u in 𝓝 t, c.Spans p l u w := by
  have good (i : c.Panel) : Continuous fun u => c.reach u w i :=
    continuous_const.mul ((c.continuous_extraTime ..).sub (c.continuous_extraTime ..)).rexp
  have pairs : ∀ᶠ u in 𝓝 t, ∀ i j : Leg, c.reach t w (.inl j) < w (.inl i) →
      c.reach u w (.inl j) < w (.inl i) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr
      fun x => (good _).continuousAt.eventually (gt_mem_nhds x)
  have ratios : ∀ᶠ u in 𝓝 t, ∀ i j : Leg, c.reach u w (.inl j) < p * w (.inl i) :=
    eventually_all.mpr fun _ => eventually_all.mpr
      fun _ => (good _).continuousAt.eventually (gt_mem_nhds (h.ratio ..))
  filter_upwards [pairs, ratios] with u hu hr
  exact ⟨h.native, h.pairwise.imp (fun {_ _} => hu _ _), hr⟩

namespace Oasis.Dial

open Stereo Mandate Supply Anchor PIT

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

  {D : Daylight S} {g : Dial l a} {t : Terrain l fun _ => a}
  {I : Type} {U : UFrame I} {T : I → Terrain l fun _ => a}

lemma Open.match_self (h : g.Open D t) : g.Match t :=
  ⟨h.good.hub.symm,
    congrArg (·.tag) (h.good.stays.x.trans h.good.stays.y.symm)⟩

lemma Open.persists (h : g.Open D t)
    (cv : ∀ c ∈ g.pair.face, Tendsto (fun i => (T i).colors c) U.f (𝓝 (t.colors c)))
    (ok : ∀ᶠ i in U.f, g.Match (T i) ∧ Terrain.Fits g.pair.face (T i)) :
    ∀ᶠ i in U.f, g.Open D (T i) := by
  have hub := cv g.left (Finset.mem_union_left _ g.left.property)
  have temp : ∀ᶠ i in U.f, ∀ c : g.pair.face, (T i).colors c ∈ interior g.K :=
    eventually_all.mpr fun c => (cv c c.property).eventually
      (isOpen_interior.mem_nhds (h.colors c.property))
  have tend : Continuous fun z => g.lo * S.clock.fuel z g.w :=
    continuous_const.mul (S.clock.continuous_fuel.comp (continuous_id.prodMk continuous_const))
  have stock := (tend.continuousAt.tendsto.comp hub).eventually (lt_mem_nhds h.clear.stock)
  have room : ∀ᶠ i in U.f, ∀ k, 1 < g.lo * g.w k *
      (g.site t).gapForm k (S.clock.len ((T i).colors g.left)) := by
    apply eventually_all.mpr
    intro k
    have tend' : Continuous fun z => g.lo * g.w k * (g.site t).gapForm k (S.clock.len z) :=
      continuous_const.mul ((LinearMap.continuous_of_finiteDimensional _).comp S.clock.continuous_len)
    exact (tend'.continuousAt.tendsto.comp hub).eventually (lt_mem_nhds (h.clear.room k))
  have spans := hub.eventually h.good.spans.eventually_color
  filter_upwards [ok, temp, stock, room, spans] with i hi htemp hstock hroom hspans
  refine { h with good := ?_, clear := ⟨h.clear.pos,hstock,hroom⟩,
                   colors := fun {_} hc => htemp ⟨_,hc⟩ }
  refine ⟨h.good.panels, h.good.dim, ⟨h.good.sane.diff,h.good.sane.ordinary,h.good.sane.native⟩,
    h.good.left,h.good.right,⟨rfl,?_⟩,hi.2,hi.1.1.symm,hspans⟩
  exact congrArg (fun z => (⟨a,z⟩ : l.Quake)) hi.1.2.symm

lemma Open.prices (h : g.Open D t)
    (cv : ∀ c ∈ g.pair.face, Tendsto (fun i => (T i).colors c) U.f (𝓝 (t.colors c)))
    (x : Qty) :
    Tendsto (fun i => g.price (T i) x) U.f (𝓝 (g.price t x)) := by
  have hp : Tendsto (fun i => (g.patch (T i) x).polar) U.f (𝓝 (g.patch t x).polar) := by
    refine tendsto_pi_nhds.mpr fun k => tendsto_finsetSum _ fun c hc => ?_
    exact tendsto_const_nhds.mul (tendsto_pi_nhds.mp
      (S.clock.continuous_len.continuousAt.tendsto.comp (cv c hc)) k)
  have hs := (LinearMap.continuous_of_finiteDimensional
    (S.clock.signed.comp S.clock.span)).continuousAt.tendsto.comp hp
  exact S.clock.tendsto_contact tendsto_const_nhds hs tendsto_const_nhds
    (fun i => (h.pos.trans_le (h.speed i)).ne')

theorem annual : Annual D g :=
  fun h ok =>
    ⟨h.persists h.climate.colors (h.sync.and ok), h.prices h.climate.colors⟩

end Oasis.Dial
end OAI.NumberTheory.Langlands.LatticeModifications

/-!
# Approval of the months

Epoch climates at an approved deck are themselves approved sufficiently
often. This includes the exact matching condition on tag limits; the
matching of individual tags holds eventually within the month.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter _root_.Topology Supply Stereo

lemma TagSynch.total {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K]
    [IsUltrametricDist K] [CharP K p] [PerfectRing K p] {ι : Type}
    {u v : ι → Tag p K} (h : ∀ d, TagSynch d u v) : u = v := by
  have hp := Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt (p := p) Fact.out) :
    1 < (p : ℝ))
  funext i
  apply Tag.ext
  apply sub_eq_zero.mp
  apply Witt.bracket_sep
  intro d
  simpa only [Tags.integralDepth, mul_div_cancel_right₀ _ hp.ne'] using h (d * Real.log p) i

namespace Oasis
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {D : Daylight S} {g : Dial l a}
  {I : Type} {U : UFrame I} {s : Script} {ask : Terrain l (fun _ => a) → s.Request}
  {x : Well l a U s}

namespace Dial

variable {t : Terrain l fun _ => a} {T : I → Terrain l fun _ => a}

lemma syncX (h : g.pair.Good) (c : Terrain.Climate U g.pair.face T t) (d : ℝ) :
    ∀ᶠ i in U.f, TagSynch d ((T i).venue.tag g.b.x) (t.venue.tag g.b.x) := by
  have e : g.pair.x ∈ g.pair.face.slots := by simp [h.slots]
  exact eventually_all.mpr fun k => c.venue _ e k d

lemma match_limit (h : g.pair.Good) (c : Terrain.Climate U g.pair.face T t)
    (sync : ∀ᶠ i in U.f, g.Match (T i)) : g.Match t := by
  refine ⟨?_, TagSynch.total fun d => ?_⟩
  · exact tendsto_nhds_unique (c.colors _ (Finset.mem_union_left _ g.left.property))
      ((c.colors _ (Finset.mem_union_right _ g.right.property)).congr'
        (sync.mono fun _ hi => hi.1.symm))
  · have e : g.pair.y ∈ g.pair.face.slots := by simp [h.slots]
    have z : ∀ᶠ i in U.f, TagSynch d ((T i).venue.tag g.b.z) (t.venue.tag g.b.z) :=
      eventually_all.mpr fun k => c.venue _ e k d
    obtain ⟨i,xi,zi,si⟩ := ((syncX h c d).and (z.and sync)).exists
    refine xi.symm.trans ?_
    rw [si.2]; exact zi

lemma Approval.months (h : g.Approval D U T t) (e : U.Epoch)
    {δ : ℝ} (hδ : 0 < δ) (d : ℝ) :
    ∀ᶠ i in U.f, ∀ y,
      Terrain.Climate (e.inn i) g.pair.face T y → Terrain.Fits g.pair.face y →
      g.Approval D (e.inn i) T y ∧
        TagSynch d (y.venue.tag g.b.x) (t.venue.tag g.b.x) ∧
        ∀ c ∈ g.pair.face, dist (y.colors c) (t.colors c) < δ := by
  have : Nonempty (Terrain l fun _ => a) := ⟨t⟩
  refine U.eventually_forall.mpr fun y => Ultrafilter.eventually_imp.mpr fun rows =>
    Ultrafilter.eventually_imp.mpr fun fits => ?_
  have w : Tendsto (fun i : Σ _i : I, I => i.2) (U.bind e.inn).f U.f :=
    tendsto_def.2 fun _ hp => e.eventually_iff.mp hp
  have c := Terrain.climate_of_rows rows (h.climate.pullFamily w)
  have sync := e.eventually_iff.mp h.sync
  have op := h.persists c.colors (((rows.and sync).mono fun _ z => match_limit h.twin z.1 z.2).and fits)
  have colors : ∀ᶠ i in U.f, ∀ z : g.pair.face, dist ((y i).colors z) (t.colors z) < δ :=
    eventually_all.mpr fun z => (c.colors z z.property).eventually (Metric.ball_mem_nhds _ hδ)
  filter_upwards [op, rows, sync, syncX h.twin c d, colors]
    with i o r s v k using ⟨⟨o,r,s⟩,v,fun _ hz => k ⟨_,hz⟩⟩

lemma Pass.seasons {d : Deck U} (h : g.Pass D d T t) : Terrain.Season U g.pair.face T ∧
    Terrain.Season.In g.pair.face T d.epoch := by
  obtain ⟨_,v,s,i⟩ := h.under
  have sub := v.covered h.covers
  exact ⟨s.mono sub, (i _ (v.valid.first_mem v.nonempty)).mono sub⟩

end Dial
end Oasis
end OAI.NumberTheory.Langlands.LatticeModifications

/-!
# Paying for the point aperture at half speed
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Filter Supply Stereo

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {D : Daylight S} {g : Dial l a}
  {I : Type} {U : UFrame I} {s : Script} {ask : Terrain l (fun _ => a) → s.Request}
  {x : Well l a U s}

namespace Dial

variable {t : Terrain l fun _ => a} {T : I → Terrain l fun _ => a}

lemma Open.clearance (h : g.Open D t) {A : Badges} {c : Supply.Col}
    {r : l.RootDay a} (hzn : D.horizon r g.K g.σ ≤ g.hi)
    (cover : g.hi * g.j ≤ A.width c) :
    (g.j : ℝ) ≤ D.aperture r g.K (g.σ / 2) A := by
  have p := Daylight.pays h.pos hzn (Rat.cast_nonneg.mpr h.aperture.le)
    (cover.trans (A.width_le_load c))
  change _ ≤ D.rate l r g.K * (g.σ / 2) * A.load
  linarith

lemma Approval.dawns (h : g.Approval D U T t) {z} {A : Badges}
    (day : Terrain.On U g.pair.face A z) {j}
    (slots : A.slots = {j}) (mild : ∀ b ∈ A, b.exp < 1)
    {c : Supply.Col} {r : l.RootDay a} (hzn : D.horizon r g.K g.σ ≤ g.hi)
    (cover : g.hi * g.j ≤ A.width c)
    {f : Fleck (fun i => (T i).venue) j}
    (light : f.FirstLight U r)
    (native : S.clock.Native p (a.order false) f.blot.w) (fast : ∀ i, g.σ / 2 ≤ f.blot.w i) :
    D.Morn U T t z A f g.j :=
  ⟨h.climate.mono day.face, day.flight, h.good.sane.ordinary, slots, mild, native,
   _, _, _, light, h.day, fun _ hb => interior_subset (h.colors (day.col hb)),
   half_pos h.pos, fast, h.clearance hzn cover⟩

end Dial

theorem Well.Licensed.stageLightAt (h : x.Licensed D ask g)
    {r : l.RootDay a} (hzn : D.horizon r g.K g.σ ≤ g.hi) : x.StageLightAt D g r := by
  rintro j f sub slots k hk ⟨c,_,hc⟩
  filter_upwards [h.dispatch hk, h.pass.seasons.2,
    h.pass.approval.months x.d.epoch zero_lt_one 0] with i d season months
  have mild : ∀ b ∈ k.toll i, b.exp < 1 := fun _ => Tokens.pay_exp_lt_one
  have day : Terrain.On (x.d.epoch.inn i) g.pair.face (k.toll i) x.zoom :=
    ⟨d.frame.face.trans sub, d.frame.flight⟩
  obtain ⟨t,a,b⟩ := season.limit
  refine ⟨_, d.ticket, mild, day, ⟨t,b,a⟩, ?_⟩
  intro y climate fits z light hw
  have month := (months y climate fits).1
  refine month.dawns day (d.slots.trans slots) mild hzn
    (hc.le.trans (Rat.cast_le.mpr (d.bill c))) light ?_ ?_
  · rw [hw]; exact month.good.sane.native
  · rw [hw]
    exact fun i => (half_le_self month.pos.le).trans (month.speed i)

theorem Well.Licensed.stageLight (h : x.Licensed D ask g) : x.StageLight D g :=
  h.stageLightAt h.pass.approval.horizon

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
