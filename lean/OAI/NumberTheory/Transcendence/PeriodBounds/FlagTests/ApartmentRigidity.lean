module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TentGeometry

/-!
# Apartment rigidity

Starting with tent information, we know radial distances (one plan
at the point also fits the origin) and metric on the pure-bottom
and pure-top subspaces (fixed plan). Thus:

* If the apartment is straight, all distances reduce to radial distances.
* If the apartment is contracting, we can also bootstrap to the whole
  metric, by moving from the origin through the two pure subspaces.

Uses Compass.Compare CAT propagation; cf. the Hilbert-space contraction
antipodal convexity lemma in OAI.NumberTheory.Transcendence.TensorRate.Rates.Antipodal.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

variable {n : ℕ}

section
variable {X Y : Type} {g : AddCommGroup X} {k : AddCommGroup Y}
variable (c : Chart g k n)

private lemma miss (e : Y ≃+ (Fin n → X)) (q : Plan g k n) (i : Fin n) (y : Y)
    (h : ∀ j, e y j = 0) : q.E y i = 0 := by
  rw [e.injective (show e y = e 0 by ext; simp [h])]
  simp

lemma Chart.fit_zero (q : Plan g k n) : c.Fits 0 q :=
  ⟨fun _ _ h => miss c.B q _ _ (fun j => h j le_rfl),
   fun _ _ h => miss c.T q _ _ (fun j => h j le_rfl)⟩

lemma Chart.fit_bottom (b) : c.Fits (b,0) c.bottom :=
  ⟨fun i _ h => h i le_rfl, fun _ _ h => miss c.T _ _ _ (fun j => h j le_rfl)⟩

lemma Chart.fit_top (t) : c.Fits (0,t) c.top :=
  ⟨fun _ _ h => miss c.B _ _ _ (fun j => h j le_rfl), fun i _ h => h i le_rfl⟩

end

open OAI.NumberTheory.Transcendence.Schanuel GHZ.Apartment CAT Circuit
open Filter Topology

lemma continuous_energy (c : ℝ) : Continuous (energy (n := n) c) := by
  unfold energy; fun_prop

variable {ι : Type} {m : ValuedScale ι} {X Y : Safe m}

namespace Screen
variable [OperatorBounds] {s : Screen m}

lemma Gem.dist_relabel {x x' : Track X} (h : s.Gem x) (h' : s.Gem x') (e : ∀ i, X i ≃ Y i) :
    dist (s.view (x.relabel e)) (s.view (x'.relabel e)) = dist (s.view x) (s.view x') :=
  (s.link_relabel ..).dist (s.link_relabel ..) h.frame h'.frame

namespace TentGeometryLaws
variable (l : s.TentGeometryLaws) (hx : X.Warm)
include l hx

lemma gem_board (g : Color X) (p : Course m n) : s.Gem (Track.board X g p) := by
  induction n with
  | zero =>
    rw [Track.board]
    exact .zero ((s.display_diag _ _).trans (Track.showOn_wire_zero s))
  | succ n ih =>
    cases n with
    | zero => rw [Track.board]; exact (l.gem_pennant hx ..).link (s.link_relabel ..)
    | succ n =>
      rw [Track.board]; exact ((l.gem_pennant hx ..).prod (ih _)).link (s.link_relabel ..)

lemma gem_pick {d : Deck X Y n} {p} (e : d.Pick p) : s.Gem e.track :=
  (l.gem_board hx ..).link (s.link_relabel ..)

lemma dist_board (g : Color X) (p q : Course m n) :
    dist (s.view (Track.board X g p)) (s.view (Track.board X g q)) ^ 2 =
      energy X.rate (p.lim - q.lim) := by
  induction n with
  | zero => simp [Track.board,energy]
  | succ n ih =>
    have a := l.gem_pennant hx g (p.b 0) (p.t 0)
    have b := l.gem_pennant hx g (q.b 0) (q.t 0)
    cases n with
    | zero =>
      rw [Track.board, Track.board, a.dist_relabel b, l.dist_pennant hx,
        energy, Fin.sum_univ_one]
      rfl
    | succ n =>
      have r := l.gem_board hx g p.tail
      have t := l.gem_board hx g q.tail
      rw [Track.board, Track.board, (a.prod r).dist_relabel (b.prod t),
        a.dist_prod_sq b r t, ih, l.dist_pennant hx]
      exact (energy_cons X.rate (p.lim - q.lim)).symm

variable (d : Deck X Y n)

lemma exact_one_plan (x y : Pos n) (e : ∀ i, Plan (d.g i) (d.k i) n)
    (a : ∀ i, (d.c i).Fits x (e i)) (b : ∀ i, (d.c i).Fits y (e i)) :
    Exact (planForm n X.rate) (s.clock d) x y := by
  let p := Course.fixed (m := m) x
  let q := Course.fixed (m := m) y
  let u : d.Pick p := ⟨e,a⟩
  let v : d.Pick q := ⟨e,b⟩
  rw [Exact, ← l.fixed hx ⟨u,rfl⟩, ← l.fixed hx ⟨v,rfl⟩]
  have h := (l.gem_board hx d.g (p.pos e)).dist_relabel
    (l.gem_board hx d.g (q.pos e)) u.axis
  rw [show dist (s.view u.track) (s.view v.track) = _ from h, l.dist_board hx]
  refine tendsto_nhds_unique ((continuous_energy X.rate).continuousAt.tendsto.comp
    ((p.pos e).tends.sub (q.pos e).tends)) ?_
  exact tendsto_const_nhds.congr (fun i => ((e i).energy_pos X.rate (x-y)).symm)

lemma exact_origin (x : Pos n) :
    Exact (planForm n X.rate) (s.clock d) x 0 :=
  l.exact_one_plan hx d _ _ _ (d.pick (.fixed x)).fits (fun _ => Chart.fit_zero ..)

lemma exact_of_straight (g : Straight (s.clock d)) (x y : Pos n) :
    Exact (planForm n X.rate) (s.clock d) x y := by
  rw [Exact,g.step x y (x-y) 0 (by abel), l.exact_origin hx d]
  simp [planForm]

lemma exact_of_cheap (g : Cheap Set.univ (planForm n X.rate) (s.clock d)) (x y : Pos n) :
    Exact (planForm n X.rate) (s.clock d) x y := by
  have edge (z : Pos n) {w : Pos n}
      (h : Exact (planForm n X.rate) (s.clock d) w (mirror w 0)) :
      Exact (planForm n X.rate) (s.clock d) z w := by
    apply g.back trivial trivial h trivial halfTime (by norm_num) trivial
    rw [blend_mirror]
    exact l.exact_origin hx d z
  have bot (z b) : Exact (planForm n X.rate) (s.clock d) z (b,0) := by
    apply edge
    simp only [mirror,zero_sub,zero_add,Prod.neg_mk,neg_zero]
    exact l.exact_one_plan hx d _ _ _ (fun _ => Chart.fit_bottom ..) (fun _ => Chart.fit_bottom ..)
  have top (z t) : Exact (planForm n X.rate) (s.clock d) z (0,t) := by
    apply edge
    simp only [mirror,zero_sub,zero_add,Prod.neg_mk,neg_zero]
    exact l.exact_one_plan hx d _ _ _ (fun _ => Chart.fit_top ..) (fun _ => Chart.fit_top ..)
  apply g.back trivial trivial (top y (-y.2)) trivial halfTime (by norm_num) trivial
  have e : (blend y (0,-y.2) halfTime).2 = 0 := by
    ext; simp [blend]; ring
  rw [show blend y (0,-y.2) halfTime = ((blend y (0,-y.2) halfTime).1, 0)
        from Prod.ext rfl e]
  exact bot ..

end TentGeometryLaws

structure RigidApartment (s : Screen m) : Prop extends s.Floor where
  straight {X Y : Safe m} {n} (hx : X.Warm) (d : Deck X Y n) : Straight (s.clock d)
  wire {X : Safe m} (hx : X.Warm) (a b : ℝ) :
    dist (s.view (Track.wireAt X a)) (s.view (Track.wireAt X b)) ^ 2 =
      X.rate * (a-b)^2

lemma RigidApartment.tentGeometryLaws (f : s.RigidApartment) : s.TentGeometryLaws where
  toFloor := f.toFloor
  cold {X} hx g := {
    single := fun x y t => by
      rw [f.single hx,f.single hx,f.single hx]
      exact f.straight hx (Deck.one X g) (onePos x) (onePos y) t
    roof := fun {x y} _ _ _ _ t => by
      change s.clock (Deck.cross X g) (twoPos _) = _
      rw [two_blend,f.straight hx]
    wire := fun a b => by rw [single_diag,single_diag]; exact f.wire hx _ _ }

lemma RigidApartment.shiny (f : s.RigidApartment) : s.Shiny where
  toFloor := f.toFloor
  iso hx d := f.tentGeometryLaws.exact_of_straight hx d (f.straight hx d)

-- A positive-sheet metric criterion.
def Spot (s : Screen m) (X : Safe m) : Prop :=
  ∀ ⦃a b c d : ℝ⦄, a ≤ b → c ≤ d →
    dist (s.view (Track.curtainAt X a b)) (s.view (Track.curtainAt X c d)) ^ 2 =
      X.rate / 2 * ((a-c)^2 + (b-d)^2)

lemma camp_pos (g : Color X) : Positive (s.camp X g) ↔ s.Spot X := by
  constructor
  · intro h a b c d k l
    rw [← solo_curtain g k, ← solo_curtain g l, mul_add]
    exact h (x := (a,b)) (y := (c,d)) k l
  · rintro h ⟨a,b⟩ ⟨c,d⟩ k l
    change dist (s.view (Deck.solo X g _)) (s.view (Deck.solo X g _)) ^ 2 = _
    rw [solo_curtain _ k, solo_curtain _ l, h k l, mul_add]
    rfl

lemma Light.tentGeometryLaws (f : s.Light) (h : ∀ X : Safe m, X.Warm → s.Spot X) :
    s.TentGeometryLaws where
  toFloor := f.toFloor
  cold hx g := ((f.spring hx g).full ((camp_pos g).mpr (h _ hx))).cold

lemma Light.shiny (f : s.Light) (h : ∀ X : Safe m, X.Warm → s.Spot X) :
    s.Shiny where
  toFloor := f.toFloor
  iso hx d := (f.tentGeometryLaws h).exact_of_cheap hx d (f.cheap hx d)

namespace Shiny

variable (f : s.Shiny)
include f

lemma light : s.Light where
  toFloor := f.toFloor
  cheap hx d _ _ _ _ := le_of_eq (f.iso hx d _ _)

lemma single_iso (hx : X.Warm) (g : Color X) (x y) :
    Exact (s.camp X g).area (s.camp X g).single x y := by
  rw [Exact, f.single hx, f.single hx, f.iso hx, one_d]

lemma spot (hx : X.Warm) : s.Spot X :=
  (camp_pos (hue X)).mp (fun _ _ _ _ => f.single_iso hx ..)

lemma tentGeometryLaws : s.TentGeometryLaws :=
  f.light.tentGeometryLaws (fun _ => f.spot)

lemma icy : s.RigidApartment where
  toFloor := f.toFloor
  straight hx d := straight_of_exact (f.iso hx d)
  wire hx := f.tentGeometryLaws.wire hx

end Shiny
end Screen
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
