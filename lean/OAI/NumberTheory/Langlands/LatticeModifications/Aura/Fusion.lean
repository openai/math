module
public import OAI.NumberTheory.Langlands.LatticeModifications.Aura.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Aura.Orbit
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Sides
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Orbit ignition away from the cradle

The static oasis supplies the orbit registration and the orbit
credentials (just change the cradle of the well).
`fusion` gets authenticity at a stationary campaign given the
mixed spend cap. `fusion_all` gives it even at all nodes, when
we have a uniform rate to spare.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Aura

open Oasis Filter Supply Stereo Almanac Anchor

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I} {s : Script}
  {D : Daylight S} {g : Dial l a} {x : Well l a U s}
  {k : Sticker I}

theorem registers {ask} (h : x.Licensed D ask g)
    (service : Kindling D o l a) (orders : x.Orders g k) :
    ∀ᶠ i in U.f, ∀ t,
      Terrain.Climate (x.d.epoch.inn i) g.pair.face x.T t → Terrain.Fits g.pair.face t →
      ∀ r : l.RootDay a, D.horizon r g.K g.σ ≤ g.hi →
      (view (x.book o g k) r).Registered (x.d.epoch.inn i) (x.stamp g k i) t := by
  have twin := h.pass.approval.twin
  filter_upwards [(h.static service orders).2,
    h.dispatch (orders.left twin),h.dispatch (orders.right twin)] with i hd X Y t c f r e
  have d := hd t c f
  exact ⟨d.part,d.route,d.valid,d.same,
    fun p hp => (X.launch d.approval service Finset.subset_union_left twin.left
      (orders.left_high twin) e p hp).2,
    fun p hp => (Y.launch d.approval service Finset.subset_union_right twin.right
      (orders.right_high twin) e p hp).2⟩

variable {ask : Terrain l (fun _ => a) → s.Request}

omit [VelocityKit] [Serre.Available] in
lemma move (h : x.Licensed D ask g)
    {d : Daylight S} (n : Cradle l a) (spun : n.nest.Spun)
    (clear : d.horizon n.ref g.K g.σ ≤ g.hi) :
    x.Licensed d ask {g with n := n} := by
  refine ⟨⟨?_,h.pass.covers,h.pass.under⟩,h.ok⟩
  have p := h.pass.approval
  exact ⟨⟨p.good,⟨rfl,spun⟩,p.day,p.pos,p.speed,clear,p.aperture,
    p.ordered,p.clear,p.colors⟩, p.climate,p.sync⟩


abbrev range {p : Nat.Primes} {l : S.Scope p} (D : Daylight S)
    (g : Dial l a) : Set (l.RootDay a) :=
  {r | D.horizon r g.K g.σ ≤ g.hi}

/-- Mixed spend pledge on licensed campaigns. -/
def Flare (D : Daylight S) (o : Outpost B) {l : S.Scope o.p}
    (ask : Terrain l (fun _ => a) → s.Request) (g : Dial l a) : Prop :=
  ∀ {I : Type} {U : UFrame I} {x : Well l a U s},
    x.Licensed D ask g → (∀ i, g.σ < g.w i) →
    ∀ {k}, x.Orders g k →
    Mixed (x.book o g k) U (g.price x.t k.fare) (range D g)

theorem fusion (service : Kindling D o l a) (master : Master o l)
    (bis : Bisection o l) (flare : Flare D o ask g) :
    Run D o ask g (range D g) := by
  intro I U x lic fixed speed k ord
  have : U.CI := by
    obtain ⟨_,u,_⟩ := lic.pass.under
    exact (u.valid.tempo _ (u.valid.first_mem u.nonempty)).ci
  apply Orbit.halo _ master bis
  have ap := lic.pass.approval
  exact {
    ordinary := ap.good.sane.ordinary
    support := ap.cradle
    here := ap.horizon
    receipts := (registers lic service ord).mono fun _ w =>
      w _ (ap.climate.toLegal.climate (.of_forall (congrFun fixed))) ap.good.fits
    mixed := flare lic speed ord
    cred := fun n hz spun => service.pavilion.credentials
      (move lic n spun hz) ord
  }

theorem fusion_all {base : Daylight S}
    (run : Run D o ask g (range D g))
    (rate : ∀ t, g.Open base t → ∀ r : l.RootDay a,
      base.rate l g.n.ref g.K ≤ D.rate l r g.K) :
    Run base o ask g Set.univ := by
  intro I U x lic fixed speed k ord
  have p := lic.pass.approval
  have all (r : l.RootDay a) : D.horizon r g.K g.σ ≤ g.hi := by
    refine le_trans ?_ p.horizon
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (base.pos ..) p.pos)
      (mul_le_mul_of_nonneg_right (rate x.t p.toOpen _) p.pos.le)
  have clear := move lic g.n p.cradle.spun (all _)
  have set : range D g = Set.univ := Set.eq_univ_of_forall all
  rw [← set]
  exact run clear fixed speed ord

end OAI.NumberTheory.Langlands.LatticeModifications.Aura
