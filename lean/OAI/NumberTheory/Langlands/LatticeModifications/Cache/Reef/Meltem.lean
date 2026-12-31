module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Launch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Net
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Leeway

/-!
# The S wind
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open Supply PIT Emission Cuisine Stereo DG _root_.CategoryTheory Seawall Filter Topology

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable (π : (W.bind Z).Reindex U) (h : Perch x U t.fx t.fy m)
  (p : x.Buttons) (s : ℕ → ℕ) (σ : Tide.Strait t)
  (r : Recipe U (x.lamp m) M)
  (rs : ∀ i, Recipe (Z i) (Tide.rowLamp π x m i) M)
  (Ω : M)

open Stand Drape

-- Cheaper through definitional seams in the venue and graph categories.
set_option backward.isDefEq.lazyProjDelta false

variable {π h σ r rs Ω} {l : Aglet I}
local notation "T₀" => h.cart σ r Ω l
local notation "Ts" => carts π h σ rs Ω l

namespace Path

-- As in Trolley.Artist, extract both stroke compatibilities separately.
variable {T : Trolley h M}
    (b : T.Backing)
    {v w : h.net.Obj} {u z : h.tX.Packet}

abbrev pier (g : T.HotX (h.node v) u) : h.hedgeY.grove.graph.Obj :=
  ⟨_,(b.ticket.some.Y _ _ g).here⟩

abbrev invoice (g : T.HotX (h.node v) u) :
    Invoice M ((posGen h.ey U t.fy m).obj (pier b g)) :=
  ⟨_,(b.ticket.some.Y _ _ g).iso⟩

abbrev Sends (g : T.HotX (h.node v) u) (k : T.HotX (h.node w) z) :=
  Signal (x := h.ey) (pier b g) (pier b k) (invoice b g) (invoice b k)

private theorem cross (g : T.HotX (h.node v) u) (k : T.HotX (h.node w) z)
    (e : h.Edge (h.node v) (h.node w)) (f : h.Step u z) :
    Sends b g k (T.hull.cross e f.arrow)
      (Freight.toll (h.drive e u z f.f) T.sat) :=
  b.ticket.some.moveY g k e f.go

set_option backward.isDefEq.respectTransparency.types false in
theorem spur (g : T.HotX (h.node v) u) (k : T.HotX (h.node w) u)
    (e : h.net.edge v w) :
    Sends b g k ((T.hull.SAt u).src.h.map (h.rawGen.map e)) (T.spur u e) := by
  have sig := cross b g k e ⟨_,.id _⟩
  rw [Perch.Step.arrow, b.id u, Perch.Hull.cross,
    h.tX.gen.map_id, CategoryTheory.Functor.map_id] at sig
  exact Eq.mp (congrArg (fun f => Sends b g k f (T.spur u e)) (Category.comp_id _)) sig

theorem heel (g : T.HotX (h.node v) u) (k : T.HotX (h.node v) z)
    (f : h.Step u z) :
    Sends b g k ((T.hull.S.src.ob _).h.map (h.tX.gen.map f.arrow))
      (T.heel v f) := by
  obtain ⟨e,id,hid,_⟩ := b.peg v
  have sig := cross b g k e f
  change h.runEdge (v := h.node v) (w := h.node v) e = 𝟙 _ at hid
  erw [Perch.Hull.cross, hid, CategoryTheory.Functor.map_id, Category.id_comp] at sig
  unfold Trolley.heel Perch.pedal
  erw [← id]
  exact sig

end Path

variable {d : Daylot Unit}

variable (π h σ r rs Ω l d) in
structure Meltem where
  camp : Camp π h σ r rs Ω
  spring : Spring π h l
  dry : (T₀).Backing
  ruler : Ruler (x.machine m) Idle (Probe.Line ℚ d.degree)
  cal : ruler.Calibrated h.billX.edict (d.stencil t.fx)
  bright : (T₀).Bright cal.pencil
  ok : L → Prop
  large : ∀ᶠ i in W.f, ok i
  wet i : ok i → (Ts i).Backing
  run i : ok i → (ruler.retake (π.piece i)).Calibrated
    (slice π h i).billX.edict (d.stencil t.fx)

namespace Meltem

variable (b : Meltem π h σ r rs Ω l d)

abbrev rod : Seawall.Rod h d := b.cal.pencil
abbrev again i (a : b.ok i) : Seawall.Rod (slice π h i) d := (b.run i a).pencil
abbrev tick := b.rod.f.obj

abbrev flat := (((T₀).SPlane b.rod).post (fy π h).h).pre (lands π h)
abbrev pack i a := (Ts i).SPlane (b.again i a)

variable {v w : Nut π h} {u z : Probe.Line ℚ d.degree}

abbrev Hot (v : Nut π h) u := (T₀).HotX (nut v) (b.tick u)

theorem lasts u i (a : b.ok i) : Lasts π (b.tick u) i :=
  ((b.again i a).f.obj u).ok

structure Glow (v : Nut π h) (u : Probe.Line ℚ d.degree) (i : L) : Prop where
  ok : b.ok i
  shell : Shell v i
  hot : (Ts i).HotX (nuts v i shell) ((b.again i ok).f.obj u)

abbrev net (g : b.Hot v u) : NetY σ r rs Ω l v (b.tick u) where
  dry := ⟨_,b.dry.ticket.some.Y _ _ g⟩
  ok := b.Glow v u
  large := by
    filter_upwards [b.large,v.eligible,b.camp.market.steady _ _ _ b.spring g] with i a j k
    exact ⟨a,j,k j (b.lasts u i a)⟩
  shell _ a := a.shell
  lasts i a := b.lasts u i a.ok
  wet i a := ⟨_,(b.wet i a.ok).ticket.some.Y _ _ a.hot⟩

def boat (g : b.Hot v u) : Boat (slip π h) b.flat b.pack v u where
  on := b.Glow v u
  active _ a := a.ok
  ok _ a := a.shell
  m := b.camp.my.launch (b.net g).invoice (b.net g).retaking
  floats := b.camp.my.launch_floats (b.net g).invoice (b.net g).retaking
    (b.camp.clearsY b.spring (b.net g) g)

theorem swims (g : b.Hot v u) (k : b.Hot w u) (e : (berth π h).edge v w) :
    Swims (b.boat g) (b.boat k) e := by
  let a := b.net g
  let c := b.net k
  let E := (lands π h).map e
  let f := ((T₀).SPlane b.rod).wire E u
  let sh := (T₀).spur (b.tick u) E
  obtain ⟨t',ht⟩ := b.camp.my.signal_haul a.clip c.clip a.invoice c.invoice
    a.retaking c.retaking (f := f) (s := sh)
    (Path.spur b.dry (v := (lands π h).obj v) (w := (lands π h).obj w) (u := b.tick u) g k E)
  refine ⟨t', ht.mono fun i h' j y z => h' y z _ ?_⟩
  exact Path.spur (b.wet i y.ok) (v := (slip π h i).obj v y.shell)
    (w := (slip π h i).obj w z.shell) (u := (b.again i y.ok).f.obj u)
    y.hot z.hot ((slip π h i).map e j y.shell z.shell)

abbrev step (f : u ⟶ z) : h.Step (b.tick u) (b.tick z) :=
  ⟨_, b.cal.go f⟩
abbrev steps i a (f : u ⟶ z) : (slice π h i).Step
    ((b.again i a).f.obj u) ((b.again i a).f.obj z) :=
  ⟨_, (b.run i a).go f⟩

theorem runs (g : b.Hot v u) (k : b.Hot v z) (p : u ⟶ z) :
    Runs (b.boat g) (b.boat k) p := by
  let a := b.net g
  let c := b.net k
  let V := (lands π h).obj v
  let f := ((T₀).SPlane b.rod).thread V p
  obtain ⟨t',ht⟩ := b.camp.my.signal_haul a.clip c.clip a.invoice c.invoice
    a.retaking c.retaking (f := f) (s := (T₀).heel V (b.step p))
    (Path.heel b.dry (v := V) g k (b.step p))
  refine ⟨t', ht.mono fun i h' y z => h' y z _ ?_⟩
  exact Path.heel (b.wet i y.ok) (v := (slip π h i).obj v y.shell) y.hot z.hot (b.steps i y.ok p)

theorem regatta : Nonempty (Regatta (slip π h) b.flat b.pack (lineHigh d.degree)) :=
  ⟨⟨b.Hot, fun v => b.bright.high (nut v), fun _ _ => b.boat,
    fun _ _ _ p g k => b.runs g k p,
    fun e => .of_forall fun _ g k => b.swims g k e⟩⟩

end Meltem
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
