module

public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Travel

/-!
# Plots: fixed-palette travel

Retains the machinery of realms for timing, tiles, prescriptions and travel;
with just a single palette and no entries. Useful e.g. for a specialization
where only one palette continues to the endpoint.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Travel

open Supply CategoryTheory
open scoped Classical

variable {I : Type}

/-- A realm with a single palette. -/
structure Plot (U : UFrame I) (N : Type*) (F : Face) where
  time : Tempo U → Prop
  works : Deck U → N → Prop
  agree : Deck U → N → N → Prop

/-- Underlying category-valued construction at a fixed palette. -/
structure Track (N C : Type*) [Category* C] where
  obj : N → C
  incl (m n : N) : obj m ⟶ obj n

variable {U : UFrame I} {N C : Type*} [Category* C] {F : Face}

abbrev Track.tram (T : Track N C) : Tram N C where
  obj _ := T.obj
  incl _ := T.incl
  enter _ _ _ := 𝟙 _

abbrev Tram.track (T : Tram N C) (F : Face) : Track N C :=
  ⟨T.obj F, T.incl F⟩

namespace Plot

@[ext]
structure Point (U : UFrame I) (N : Type*) where
  tempo : Tempo U
  name : ℕ
  data : N

def Point.card (x : Point U N) (F : Face) : Card U :=
  ⟨x.tempo, F, x.name⟩

abbrev Point.stop {P : Type*} (x : Point U N) (p : P) : Stop U P N :=
  ⟨p, x.tempo, x.name, x.data⟩

variable (Z : Plot U N F)

structure Layout (d : Deck U) : Prop where
  valid : d.Valid
  time : ∀ a ∈ d, Z.time a.tempo
  shape : ∀ a ∈ d, a.shape = F
  nonempty : d.Nonempty

structure Station (d : Deck U) (m : N) : Prop extends Z.Layout d where
  works : Z.works d m

structure Inc (d : Deck U) (m : N) (d' : Deck U) (m' : N) : Prop where
  src : Z.Station d m
  tgt : Z.Station d' m'
  deck : d ⊆ d'
  agree : Z.agree d m m'

def Apt (x : Point U N) : Prop :=
  Z.Station {x.card F} x.data

structure Link (x y : Point U N) : Prop where
  src : Z.Apt x
  tgt : Z.Apt y
  step : x.tempo.Step y.tempo
  ne : x.name ≠ y.name

structure Tile (x y : Point U N) (n : N) : Prop extends Z.Link x y where
  station : Z.Station {x.card F, y.card F} n
  agree₁ : Z.agree {x.card F} x.data n
  agree₂ : Z.agree {y.card F} y.data n

structure Valid : Prop where
  tempo : ∀ {t}, Z.time t → t.Valid
  mix : ∀ {s t}, Z.time s → Z.time t → s ≤ t → Z.time (hybrid s t)
  equiv : ∀ d, Equivalence (Z.agree d)
  extend {d} : Z.Layout d →
    ∀ S : Finset (Deck U × N),
      (∀ x ∈ S, x.1 ⊆ d ∧ Z.Station x.1 x.2) →
      (∀ x ∈ S, ∀ y ∈ S, (x.1 ∩ y.1).Nonempty → Z.agree (x.1 ∩ y.1) x.2 y.2) →
      ∃ n, Z.Station d n ∧ ∀ x ∈ S, Z.agree x.1 x.2 n

/-- Singleton palette. -/
structure One (F : Face)

instance : Canvas (One F) := ⟨fun _ => F⟩

instance : Preorder (One F) where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

def realm : Realm U (One F) N where
  pal _ := True
  time := Z.time
  works d _ := Z.works d
  agree := Z.agree

end Plot

open Plot (Point)

namespace Track

structure Valid (T : Track N C) (Z : Plot U N F) : Prop where
  valid : Z.Valid
  incl_comp {d m d' m' d'' m''} :
    Z.Inc d m d' m' → Z.Inc d' m' d'' m'' →
    T.incl m m' ≫ T.incl m' m'' = T.incl m m''
  incl_iso {d m d' m'} :
    Z.Inc d m d' m' →
    (∃ a ∈ d, ∀ c ∈ d', c.tempo ≤ a.tempo) →
    IsIso (T.incl m m')

/-- Travel in a plot. -/
def run (T : Track N C) (Z : Plot U N F) (x y : Point U N) :
    T.obj x.data ⟶ T.obj y.data :=
  T.tram.travel Z.realm (x.stop ⟨⟩) (y.stop ⟨⟩)

end Track

variable {Z : Plot U N F} {d d' : Deck U} {m m' n : N} {x y z : Point U N}

namespace Plot

theorem Layout.toRealm (h : Z.Layout d) : Z.realm.Layout d ⟨⟩ :=
  ⟨trivial,h.valid,h.time,fun a ha => ⟨⟨⟩,trivial,trivial,(h.shape a ha).symm⟩,
    h.nonempty.imp fun _ ha => ⟨ha,h.shape _ ha⟩⟩

theorem Layout.ofRealm (h : Z.realm.Layout d ⟨⟩) : Z.Layout d :=
  ⟨h.valid,h.time,fun a ha => let ⟨_,_,_,e⟩ := h.small a ha; e.symm,
    h.top.imp fun _ => And.left⟩

theorem Station.toRealm (h : Z.Station d m) : Z.realm.Station d ⟨⟩ m :=
  ⟨h.toLayout.toRealm,h.works⟩

theorem Station.ofRealm (h : Z.realm.Station d ⟨⟩ m) : Z.Station d m :=
  ⟨.ofRealm h.toLayout,h.works⟩

theorem Inc.ofRealm (h : Z.realm.Inc d ⟨⟩ m d' ⟨⟩ m') : Z.Inc d m d' m' :=
  ⟨.ofRealm h.src,.ofRealm h.tgt,h.deck,h.agree⟩

theorem Apt.toRealm (h : Z.Apt x) : Z.realm.Apt (x.stop ⟨⟩) :=
  Station.toRealm h

theorem Apt.ofRealm (h : Z.realm.Apt (x.stop ⟨⟩)) : Z.Apt x :=
  Station.ofRealm h

theorem Apt.in_time (h : Z.Apt x) : Z.time x.tempo :=
  h.toRealm.in_time

theorem Link.toRealm (h : Z.Link x y) : Z.realm.Link (x.stop ⟨⟩) (y.stop ⟨⟩) :=
  ⟨h.src.toRealm,h.tgt.toRealm,h.step,trivial,h.ne⟩

theorem Tile.toRealm (h : Z.Tile x y n) : Z.realm.Tile (x.stop ⟨⟩) (y.stop ⟨⟩) n :=
  ⟨h.toLink.toRealm,h.station.toRealm,h.agree₁,h.agree₂⟩

theorem Tile.ofRealm (h : Z.realm.Tile (x.stop ⟨⟩) (y.stop ⟨⟩) n) : Z.Tile x y n :=
  ⟨⟨.ofRealm h.src, .ofRealm h.tgt,h.step,h.ne⟩,.ofRealm h.station,h.agree₁,h.agree₂⟩

theorem Tile.inc₁ (h : Z.Tile x y n) :
    Z.Inc {x.card F} x.data {x.card F, y.card F} n :=
  ⟨h.src,h.station,by simp,h.agree₁⟩

theorem Tile.inc₂ (h : Z.Tile x y n) :
    Z.Inc {y.card F} y.data {x.card F, y.card F} n :=
  ⟨h.tgt,h.station,by simp,h.agree₂⟩

namespace Valid
variable (v : Z.Valid)
include v

theorem realm : Z.realm.Valid where
  joined _ _ _ := ⟨⟨⟩,id,trivial,fun _ _ => ⟨trivial,trivial,trivial⟩,
    monotone_id.monotoneOn _⟩
  shape_mono _ _ _ := le_refl F
  tempo := v.tempo
  mix := v.mix
  equiv := v.equiv
  extend hl S hs he := by
    obtain ⟨n,hn,a⟩ := v.extend (.ofRealm hl) S (fun x hx =>
      let ⟨h,_,_,h'⟩ := hs x hx; ⟨h,.ofRealm h'⟩) he
    exact ⟨n,hn.toRealm,a⟩

theorem has_point {t} (time : Z.time t) (k : ℕ) : ∃ a, Z.Apt ⟨t,k,a⟩ :=
  (v.realm.has_stop (by exact trivial) time k).imp fun _ => Apt.ofRealm

theorem has_tile (h : Z.Link x y) : ∃ n, Z.Tile x y n :=
  (v.realm.has_tile h.toRealm).imp fun _ => Tile.ofRealm

theorem via_hybrid (hx : Z.Apt x) (hy : Z.Apt y) (t : x.tempo ≤ y.tempo)
    {k} (nx : x.name ≠ k) (ny : k ≠ y.name) :
    ∃ m n₁ n₂, Z.Tile x ⟨hybrid x.tempo y.tempo,k,m⟩ n₁ ∧
               Z.Tile ⟨hybrid x.tempo y.tempo,k,m⟩ y n₂ := by
  obtain ⟨m,n,s,h,k'⟩ := v.realm.via_hybrid (b := ⟨⟩) hx.toRealm hy.toRealm t
    trivial trivial trivial nx ny
  exact ⟨_,_,_,.ofRealm h,.ofRealm k'⟩

theorem via (hx : Z.Apt x) (hy : Z.Apt y) (t : x.tempo ≤ y.tempo) :
    ∃ z m n, Z.Tile x z m ∧ Z.Tile z y n := by
  obtain ⟨_,_,_,h,k⟩ := v.via_hybrid hx hy t (k := x.name+y.name+1) (by omega) (by omega)
  exact ⟨_,_,_,h,k⟩

end Valid

/-- Domain restriction relation. -/
structure Sub (Z Z' : Plot U N F) : Prop where
  station : ∀ {d m}, Z.Station d m → Z'.Station d m
  agree : ∀ {d m n}, Z.agree d m n → Z'.agree d m n

theorem Sub.realm {Z' : Plot U N F} (h : Z.Sub Z') : Z.realm.Sub Z'.realm where
  station g := (h.station (.ofRealm g)).toRealm
  agree := h.agree

end Plot

namespace Track.Valid
variable {T : Track N C} (v : T.Valid Z)
include v

theorem tram : T.tram.Valid Z.realm where
  valid := v.valid.realm
  incl_comp h k _ _ _ := v.incl_comp (.ofRealm h) (.ofRealm k)
  incl_iso h _ _ := v.incl_iso (.ofRealm h)
  enter_comp _ _ _ _ _ _ := Category.id_comp _
  enter_iso _ _ _ _ := by exact inferInstanceAs (IsIso (𝟙 _))
  comm _ _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

theorem id (hx : Z.Apt x) : T.run Z x x = 𝟙 _ :=
  v.tram.travel_id hx.toRealm

@[reassoc]
theorem comp (hx : Z.Apt x) (hy : Z.Apt y) (hz : Z.Apt z)
    (s : x.tempo ≤ y.tempo) (t : y.tempo ≤ z.tempo) :
    T.run Z x y ≫ T.run Z y z = T.run Z x z :=
  v.tram.travel_comp hx.toRealm hy.toRealm hz.toRealm s t

theorem iso (hx : Z.Apt x) (hy : Z.Apt y) (t : x.tempo = y.tempo) :
    IsIso (T.run Z x y) :=
  v.tram.travel_iso hx.toRealm hy.toRealm t

theorem tile_iso (h : Z.Tile x y n) : IsIso (T.incl y.data n) :=
  v.tram.tile_tgt_iso h.toRealm

theorem tile_factor (h : Z.Tile x y n) :
    letI := v.tile_iso h
    T.run Z x y = T.incl x.data n ≫ inv (T.incl y.data n) := by
  rw [run, v.tram.travel_eq h.toRealm, Tram.direct,
    Tram.back_eq (v.tram.tile_tgt_iso h.toRealm)]
  exact congrArg _ (Category.comp_id _)

@[reassoc]
theorem tile (h : Z.Tile x y n) :
    T.run Z x y ≫ T.incl y.data n = T.incl x.data n := by
  rw [v.tile_factor h, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

theorem mono {Z' : Plot U N F} (v' : T.Valid Z') (h : Z.Sub Z')
    (hx : Z.Apt x) (hy : Z.Apt y) (t : x.tempo ≤ y.tempo) :
    T.run Z x y = T.run Z' x y :=
  v.tram.travel_mono v'.tram h.realm hx.toRealm hy.toRealm t

theorem square {I' : Type} {U' : UFrame I'} {N' : Type*} {T' : Track N' C}
    {F' : Face} {Z' : Plot U' N' F'} {x' y' : Point U' N'} {n' : N'}
    {f : T.obj x.data ⟶ T'.obj x'.data} {g : T.obj y.data ⟶ T'.obj y'.data}
    (v' : T'.Valid Z') (h : Z.Tile x y n) (h' : Z'.Tile x' y' n')
    (k : T.obj n ⟶ T'.obj n')
    (a : CommSq (T.incl x.data n) f k (T'.incl x'.data n'))
    (b : CommSq (T.incl y.data n) g k (T'.incl y'.data n')) :
    CommSq (T.run Z x y) f g (T'.run Z' x' y') := by
  have := v'.tile_iso h'
  constructor
  rw [← cancel_mono (T'.incl _ n'), Category.assoc, Category.assoc, v'.tile h', ← b.w,
    v.tile_assoc h]
  exact a.w

end Track.Valid

variable {P : Type*} [Canvas P] [Preorder P] {R : Realm U P N} {p : P}

namespace Realm

def plot (R : Realm U P N) (p : P) : Plot U N (shape p) where
  time := R.time
  agree := R.agree
  works d := R.works d p

theorem layout_plot (hp : R.pal p) (h : (R.plot p).Layout d) : R.Layout d p :=
  ⟨hp,h.valid,h.time,fun a ha => ⟨p,hp,le_rfl,(h.shape a ha).symm⟩,
    h.nonempty.imp fun _ ha => ⟨ha,h.shape _ ha⟩⟩

theorem active_plot (hp : R.pal p) (h : (R.plot p).Station d m) : R.Active d p p :=
  ⟨hp,le_rfl,fun a ha => (h.shape a ha).ge⟩

theorem station_plot (hp : R.pal p) (h : (R.plot p).Station d m) : R.Station d p m :=
  ⟨layout_plot hp h.toLayout,h.works⟩

theorem inc_plot (hp : R.pal p) (h : (R.plot p).Inc d m d' m') : R.Inc d p m d' p m' :=
  ⟨station_plot hp h.src,station_plot hp h.tgt,h.deck,le_rfl,h.agree⟩

theorem apt_plot (hp : R.pal p) (h : (R.plot p).Apt x) : R.Apt (x.stop p) :=
  station_plot hp h

theorem tile_plot (hp : R.pal p) (h : (R.plot p).Tile x y n) :
    R.Tile (x.stop p) (y.stop p) n :=
  ⟨⟨apt_plot hp h.src,apt_plot hp h.tgt,h.step,le_rfl,h.ne⟩,
    station_plot hp h.station,h.agree₁,h.agree₂⟩

theorem plot_apt (h : R.Apt (x.stop p)) : (R.plot p).Apt x :=
  ⟨⟨h.valid,h.time, by rintro a ha; obtain rfl := Finset.mem_singleton.mp ha; rfl,
      Finset.singleton_nonempty _⟩,
    h.works⟩

theorem plot_tile (h : R.Tile (x.stop p) (y.stop p) n) : (R.plot p).Tile x y n :=
  ⟨⟨plot_apt h.src,plot_apt h.tgt,h.step,h.ne⟩,
   ⟨⟨h.station.valid,h.station.time,by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl|g
        · rfl
        · obtain rfl := Finset.mem_singleton.mp g; rfl,by simp⟩,
      h.station.works⟩,h.agree₁,h.agree₂⟩

theorem Valid.plot (v : R.Valid) (hp : R.pal p) : (R.plot p).Valid where
  tempo := v.tempo
  mix := v.mix
  equiv := v.equiv
  extend hl S hs he := by
    obtain ⟨_,h,a⟩ := v.extend (layout_plot hp hl) S (fun x hx =>
      ⟨(hs x hx).1,p,le_rfl,station_plot hp (hs x hx).2⟩) he
    exact ⟨_,⟨hl,h.works⟩,a⟩

end Realm

namespace Tram.Valid
variable {T : Tram N C} (v : T.Valid R) (hp : R.pal p)
include v hp

open Realm

theorem plot : (T.track (shape p)).Valid (R.plot p) where
  valid := v.valid.plot hp
  incl_comp h k := v.incl_comp (inc_plot hp h) (inc_plot hp k)
    (active_plot hp h.src) (active_plot hp h.tgt) (active_plot hp k.tgt)
  incl_iso h := v.incl_iso (inc_plot hp h) (active_plot hp h.src) (active_plot hp h.tgt)

private theorem plot_road (h : (R.plot p).Tile x y n) :
    T.Road R (x.stop p) (y.stop p) ((T.track (shape p)).run (R.plot p) x y) := by
  have g := tile_plot hp h
  have i := v.tile_enter_iso g
  have e : T.enter (x.stop p).face (y.stop p).face (y.stop p).data = 𝟙 _ := by
    apply (cancel_mono (T.enter (x.stop p).face (y.stop p).face (y.stop p).data)).mp
    rw [Category.id_comp]
    exact v.enter_comp g.tgt g.tgt.active g.tgt.active g.tgt.active le_rfl le_rfl
  have r : T.Road _ _ _ _ := .edge g
  rw [direct,e,Category.comp_id,back_eq (v.tile_tgt_iso g)] at r
  rw [(v.plot hp).tile_factor h]
  exact r

theorem plot_run (hx : (R.plot p).Apt x) (hy : (R.plot p).Apt y) (t : x.tempo ≤ y.tempo) :
    (T.track (shape p)).run (R.plot p) x y = T.travel R (x.stop p) (y.stop p) := by
  refine v.unique (x := x.stop p) (y := y.stop p) ?_
    (v.road (apt_plot hp hx) (apt_plot hp hy) t)
  obtain ⟨_,_,_,a,b⟩ := (v.plot hp).valid.via hx hy t
  rw [← (v.plot hp).comp hx a.tgt hy a.step.1 b.step.1]
  exact .trans (v.plot_road hp a) (v.plot_road hp b)

end Tram.Valid
end OAI.NumberTheory.Langlands.LatticeModifications.Travel
