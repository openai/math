module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Kindle
public import OAI.NumberTheory.Langlands.LatticeModifications.Equity
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Vital
import OAI.NumberTheory.Langlands.LatticeModifications.Jubilee
import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Price

/-!
# Warrants complement the lower-bound step
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

open Wall Campaign AG

namespace Hall
variable {h : Hall u l}

lemma daylight (h : Hall u l) {c : Census} (basic : c.Basic) (div : h.q.Divided) :
    ∃ d : h.Day, c.accept d.k := by
  obtain ⟨D,k,hk,fit,_⟩ := Census.issue_rise basic h.z (fun _ => h.standard) (fun _ => div)
  exact ⟨⟨D,k,fit⟩,hk⟩

abbrev fresco (h : Hall u l) (P) := h.G.fresco h.r.s0 h.r.x P h.A
abbrev pig (h : Hall u l) (P) := h.g.split (h.fresco P)

namespace Day

variable (d : h.Day) {X : d.D.Rig}

abbrev ward (hx : d.k.on X) (P : Reserve) : Ward X.farm h.sky :=
  d.k.ward _ hx h.G h.r u.U h.A P h.G.views

lemma weak (hx : d.k.on X) (P) : (d.ward hx P).L ∈ X.farm.special.gd.weak :=
  d.k.price_weak _ hx _ h.valid P

lemma wage (hx : d.k.on X) (P) :
    h.σ * (d.k.crop X).gross (d.k.price X hx (h.pig P)) = h.wage P :=
  d.k.ward_cost _ hx _ _ u.U _ _ h.G.views

variable [Serre.Available.{0}]


/-- Hot tenor of matching prices, setting out all needed complements. -/
structure Tenor : Prop where
  hot (P) : h.r.Hot u.U h.A P u.v (h.tone P)
  proper (X : d.D.Rig) : (d.k.lamp X h.z).Proper
  upper {X : d.D.Rig} (hx : d.k.on X) (P) : (d.ward hx P).Upper (h.tone P) h.home
  localized {X : d.D.Rig} (hx : d.k.on X) (P) : (d.ward hx P).Local (h.tone P) h.home
  top (P) : h.Top P

private abbrev Warrant (hx : d.k.on X) (P) :=
  (d.k.lamp X h.z).Warrant h.r h.A u.v (h.tone P)
    (h.G.watcher h.r.v) h.G.views (d.ward hx P).L

private lemma top [WarrantLaw.{0,0}]
    {hx : d.k.on X} {P} (good : d.Warrant hx P) : h.Top P := by
  have base : (d.ward hx P).Upper (h.tone P) h.home := good.upper (Watcher.home ..)
  refine ⟨base.rich, fun low => ?_, fun a {c D} _ dp cover => ?_⟩
  · have w : (d.ward hx P).cost = h.wage P := d.wage hx P
    unfold Shelf
    rw [← w]
    exact base.shelf_of Snapshot.rk_bot (d.weak hx P) (by rw [w]; exact low)
  · have z : (h.G.watcher h.r.v).Sound h.r u.U h.A h.G.views (h.r.Below u.U h.A D) :=
      Watcher.below _ _ _ _ _ dp
    have deep : (d.ward hx P).Upper _ _ := good.upper z
    have hd := deep.rich.forms (.const (Station.isOpen_below ..) c)
    have hh := base.rich.forms (.const (Station.isOpen_home ..) c)

    refine hh.covers.up ((?_ : _ = _).le.trans (hd.le cover))
    rw [← base.toReady.tab_const base.rich, ← deep.toReady.tab_const deep.rich]
    exact (congrFun (good.tab_eq z) _).symm

lemma tenor [WarrantLaw.{0,0}] {c : Census}
    (rad : c.Radiant) (yes : c.accept d.k)
    (hot : ∀ P, h.r.Hot u.U h.A P u.v (h.tone P)) : d.Tenor := by
  have pro := rad.proper yes d.fits
  have good {X} (hx : d.k.on X) (P) : d.Warrant hx P := by
    obtain ⟨g,ad,m⟩ := rad.lens yes _ hx h.G h.r.v0 h.r.s0 h.r.x P h.A d.fits (fun _ => h.legal)
    exact ⟨pro X,g,ad,(hot P).vital .refl m⟩
  obtain ⟨X,hx⟩ := d.k.nonempty
  exact ⟨hot,pro,
    fun e P => (good e P).upper (Watcher.home ..),
    fun e P => (good e P).local (Watcher.home ..),
    fun P => d.top (good hx P)⟩

end Day
end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
