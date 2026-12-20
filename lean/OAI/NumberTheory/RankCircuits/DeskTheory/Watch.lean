module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Traffic
public import OAI.NumberTheory.RankCircuits.DeskTheory.Far

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}


lemma Clock.eventually_now (t : ℝ) : ∀ᶠ s in horizon, t ≤ s.now :=
  (eventually_ge (cons t 0)).mono fun _ h => h 0

namespace Reel

def bare (x : Reel C Ω α) (s : Clock) : Session S v Ω := ⟨(x.shot s).cfg,0⟩

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {R : Arena C v.2}
variable {x : Reel C Ω α} {y : Reel C Ω' β}

abbrev Watches (x : Reel C Ω α) (R : Arena C v.2) (w : World S v.1 α) :=
  Sees R x.bare 0 x.port w

lemma Pulse.bare_light (hx : x.Pulse) : Light (x.bare (v := v)) :=
  hx.light.map (fun r => (⟨r.cfg,0⟩ : Session S v Ω))

lemma Stock.finite (hx : x.Stock) : Finite α := Finite.of_surjective _ hx.onto

lemma Stock.exists_watch (hx : x.Stock) (R : Arena C v.2) :
    ∃ w : World S v.1 α, x.Watches R w := by
  have := hx.finite
  refine Sees.exists_world R hx.bare_light ?_
  filter_upwards [eventually_ge 0] with s hs
  exact ⟨⟨hx.valid hs, by simp [bare]⟩,hx.ported hs⟩

def Stock.world (hx : x.Stock) (R : Arena C v.2) : World S v.1 α :=
  (hx.exists_watch R).choose

lemma Stock.watches (hx : x.Stock) (R : Arena C v.2) :
    x.Watches R (hx.world R) :=
  (hx.exists_watch R).choose_spec

omit [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] in
lemma bare_grows {g : Ω' → Ω} {m : ℝ} {s} {z : Session S v Ω'}
    (hg : Function.Surjective g)
    (e : ∃ d, z.c = Config.pull g (Config.shift m (x.shot s).cfg) + d) :
    (x.bare s).Grows g m z :=
  ⟨hg,e,z.ts,by simp [bare]⟩

lemma Watches.vanish_residual {f : α → β} {w} (wx : (x.residual f).Watches R w) :
    w.Vanish f := by
  apply wx.vanish
  intro t
  filter_upwards [Clock.eventually_now t,Clock.eventually_now 0] with s ht hs
  refine ⟨s.now,ht,?_⟩
  simp only [bare, residual_port,residual_cfg _ hs]
  exact holds_record.add_left

variable [World.Rules S v.1]

lemma Watches.inlet {w u} (wx : x.Watches R w) (wy : y.Watches R u)
    {f} (h : x.Inlet y f) :
    w.Carries id u f := by
  obtain ⟨g,hg,e,grow⟩ := h
  refine wx.carries wy (m := 0) ?_ e
  exact Eventually.of_forall fun s => bare_grows hg (by rw [shift_zero]; exact grow s)

lemma Watches.sees {w} (wx : x.Watches R w)
    {z : Clock → Session S v Ω'} {k u} (wy : Sees R z k y.port u)
    (add : ∀ᶠ s in horizon, ∃ d, (z s).c = (y.shot s).cfg + d)
    {m f} (h : (x.placeAt m).Inlet y f) :
    w.Carries id u f := by
  obtain ⟨g,hg,e,grow⟩ := h
  refine wx.carries wy (m := m) ?_ e
  filter_upwards [add] with s ⟨d,hd⟩
  obtain ⟨b,r⟩ := grow s
  exact bare_grows hg ⟨b+d, by rw [hd,r,add_assoc]; rfl⟩

lemma Watches.attach {w} (wx : x.Watches R w) {T u}
    (wy : (x.attach T).Watches R u) :
    w.Carries id u id := by
  refine wx.rest.carries wy (g := id) (m := 0) ?_ rfl
  apply Eventually.of_forall
  intro s
  refine bare_grows Function.surjective_id ?_
  rw [pull_id,shift_zero]
  exact ⟨_,attach_cfg⟩

lemma Watches.flight {w} (wx : x.Watches R w) {f : α → β} {T}
    (hy : (x.flight f T).Stock) {u} (wy : (x.flight f T).Watches R u) :
    w.Carries f u id := by
  have := hy.finite
  apply wy.carries_cons hy.bare_light
  intro t _ wy
  apply wy.carries_cons (hy.bare_light.partial_left t)
  intro q _ wy
  refine wx.carries wy (g := id) (m := -q) ?_ rfl
  apply Eventually.of_forall
  intro s
  refine bare_grows Function.surjective_id ?_
  rw [pull_id]
  simp only [bare, flight_shot]
  change ∃ d, shift (-q) (((x.residual f).attach T).shot _).cfg = _ + d
  rw [attach_cfg,residual,attach_cfg,map_add,map_add,add_assoc]
  exact ⟨_,rfl⟩

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
