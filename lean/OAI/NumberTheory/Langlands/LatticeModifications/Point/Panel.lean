module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Airspace
public import OAI.NumberTheory.Langlands.LatticeModifications.PriceLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Frost

/-!
# Panels

Each light uses all trajectories through the lamp at one of a finite
set of offsets; uniform loss (per bank).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}

structure Projector.Panel (P : Projector S D m) (f : Face) where
  face : D.f ⊆ f
  tiles : P.g.Color → Finset (Offset S.n F)
  loss : P.g.Color → ℝ

abbrev Projector.Panel.lights {P : Projector S D m} (N : P.Panel f) : P.Lights f :=
  fun k => {
    Idx := N.tiles k
    trig g := P.trigger N.face g.val
    loss _ := N.loss k
  }

abbrev Projector.Panel.shot {P : Projector S D m} (N : P.Panel f) :=
  P.shoot N.lights

def Projector.Panel.In {P : Projector S D m} (N : P.Panel f)
    (K : Set (Offset S.n F)) : Prop :=
  ∀ k, (N.tiles k : Set (Offset S.n F)) ⊆ K

namespace Antenna

open FieldSetup Scope Quake

variable [GenericKit.{0}] (a : Antenna S B b f t)

variable [VelocityKit.{0}] (h : a.s.Wears D)
  {i : a.I} (c : a.Center i)
  (P : Projector S D (a.s.m D i)) (r : Rates.Band S.chassis P.R)
  (n : ℕ) (K : Set (Offset S.n F)) (C L : ℝ)

abbrev choir (i : a.I) := (a.ear i).choir

/-- Routine year assumptions for projecting a shot of either kind. `C` is
the cap, `L` is the body/coarse bound. -/
structure Shift : Prop where
  reach : a.Reach h K n i
  on : a.On i c
  test (x) : a.s.r.Allows D.hull n i x →
    P.hire.Testable (a.ear i).vox L (a.s.music D i x)
  valid : (a.choir i).Valid
  hears : ∃ f : Fleet B.rates a.o.p, f.has (a.ear i).vox ∧
    r.Listens f (a.s.m D i) C L P.g
  cap : 1 ≤ C
  max : a.s.u ≤ C
  min : 1 / C ≤ a.s.u

abbrev lampFilm (g) := a.film P (a.lamp c h g)

abbrev echo (k : P.g.Color) (x : a.s.sites D i) :=
  r.echo (a.choir i) P.g (a.film P x) (some k)

abbrev energy (k : P.g.Color) :=
  r.energy (a.choir i) (a.s.m D i) P.g (some k)

variable (N : P.Panel f)

abbrev sprig (k : P.g.Color) :=
  r.sprig (a.choir i) P.g (some k)
    (fun g : N.tiles k => a.lampFilm h c P g.val)
    (N.loss k)

section
omit [VelocityKit]

lemma lights (k : P.g.Color) (g : N.tiles k) :
    (N.lights k).film c g = a.lampFilm h c P g :=
  funext (a.trigger h P c N.face g)

lemma ray (k : P.g.Color) (g : N.tiles k) :
    (N.shot.cloud (o := a.ear i) c r k).ray g =
      a.echo P r k (a.lamp c h g) :=
  congrArg (fun z => r.echo (a.choir i) P.g z (some k)) (a.lights h c P N k g)

lemma sprig_eq (k : P.g.Color) :
    N.shot.cloud (o := a.ear i) c r k = a.sprig h c P r N k := by
  change r.sprig (a.choir i) P.g (some k) ((N.lights k).film c) (N.loss k) = _
  rw [show (N.lights k).film c = (fun g : N.tiles k => a.lampFilm h c P g) from
    funext (a.lights h c P N k)]

end

namespace Shift

variable {a h c P r n K C L N} (z : a.Shift h c P r n K C L)
include z

lemma bulb {g} (hg : g ∈ K) :
    Reel.Reasonable (a.lampFilm h c P g) L :=
  (z.test _ (z.reach.lamp _ z.on _ hg)).2

lemma ready (sub : N.In K) :
    N.shot.Ready (o := a.ear i) c r C L := by
  obtain ⟨f,has,hears⟩ := z.hears
  constructor
  · intro k g j
    change ((N.lights k).film c g j.val).Hot _
    rw [a.lights h]
    exact z.bulb (sub k g.2) j
  · intro k g
    erw [a.ray h]
    exact (hears has (some k)).2 (z.bulb (sub k g.2))
  · exact fun k => (hears has (some k)).1

lemma counter {d : ℝ} (hd : 0 < d) : Counter C d (a.s.u*d) :=
  ⟨hd, by
    rw [show d/C = 1/C*d by ring]
    exact mul_le_mul_of_nonneg_right z.min hd.le,
    by rw [mul_comm d]; exact mul_le_mul_of_nonneg_right z.max hd.le⟩

lemma fine (sub : N.In K)
    (claim : ∀ k, (↑(N.tiles k).card:ℝ) ≤ pot (a.s.m D i).M 0.0001 ∧
      (a.sprig h c P r N k).Sparse (a.s.m D i) (a.energy P r k) (1 / C^10)) :
    N.shot.Fine (o := a.ear i) c r C L := by
  have ready := z.ready sub
  refine ⟨ready, fun k => ⟨?_, ready.energy k⟩, ?_⟩
  · change (Fintype.card (N.tiles k) : ℝ) ≤ _
    simpa using (claim k).1
  · intro k
    rw [a.sprig_eq h]
    exact (claim k).2

lemma drowns (sub : N.In K) {d x} (hd : 0 < d) (hx : x ∈ a.crowd D i d)
    (fee : P.g.Color → ℝ) (high : a.s.u * d + d/C ≤ ∑ k, fee k)
    (cover : ∀ k, fee k ≤ 0 ∨ ∃ g ∈ N.tiles k, Rings (a.s.m D i) C d
      (a.echo P r k x) (a.echo P r k (a.lamp c h g)) (N.loss k - 2/C^10) (fee k)) :
    N.shot.Drowns (o := a.ear i) c r C L d (a.s.u * d) (a.s.music D i x) := by
  refine ⟨z.ready sub,z.test _ (z.reach.crowd d hd x hx),z.counter hd,(mul_pos a.s.pos hd).le,
    fee,high,?_⟩
  intro k
  rcases cover k with l | ⟨g,hg,ring⟩
  · exact .inl l
  refine .inr ⟨⟨g,hg⟩,?_⟩
  rw [a.ray h]
  exact ring

lemma soak (sub : N.In K) {d x} (hd : 0 < d) (hx : x ∈ a.crowd D i d)
    {k g} (hg : g ∈ N.tiles k)
    (ring : Rings (a.s.m D i) C d (a.echo P r k x) (a.echo P r k (a.lamp c h g))
      (N.loss k - 2/C^10) ((a.s.u+1)*d)) :
    N.shot.Drowns (o := a.ear i) c r C L d (a.s.u * d) (a.s.music D i x) := by
  refine z.drowns sub hd hx (fun l => if k = l then (a.s.u+1)*d else 0) ?_ ?_
  · simpa [add_mul] using add_le_add (le_refl (a.s.u*d))
      (div_le_self hd.le z.cap)
  · intro l
    split
    · next e => subst l; exact .inr ⟨_,hg,ring⟩
    · exact .inl le_rfl

end Shift

end Antenna
end OAI.NumberTheory.Langlands.LatticeModifications.Point
