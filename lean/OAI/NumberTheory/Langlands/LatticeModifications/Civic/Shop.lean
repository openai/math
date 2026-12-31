module

public import OAI.NumberTheory.Langlands.LatticeModifications.Civic.Theater
public import OAI.NumberTheory.Langlands.LatticeModifications.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Static

/-!
# Marker plaque request for a sector

Here the seam with deployment
is a Shop with package funded, at some cache. Static cache issuance
compatible with prescribed-package flare qualifications.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Civic
open ArithmeticIntersections Arith FundamentalCurve Supply Solo Billet Twilight Clearance Slam Couture
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

open Wall Filigree Moray

namespace Theater

variable (u : Theater W)

abbrev Seal := { m : Mosaic (u.s.a.profile false).word // 0 < m.dim }

abbrev center (m : u.Seal) : (u.g.shape u.g.base).Center :=
  ⟨(), fun _ => rfl, m.val, m.property⟩

end Theater

/-- One marker request to be used constantly across the sector.
We keep `mask` explicitly so the window obtained from an exhibit is literal. -/
structure Shop (u : Theater W) where
  m : u.Seal
  A : Type
  [ring : CommRing A]
  s : (u.s.a.profile false).Chart m.val A
  market : Set (MGL.AutoSpace S.n F)
  map : A →+* u.l.field.W
  mask : (u.center m).Masks u.l.field.W
  request : Locker.Request (u.center m)

namespace Shop

attribute [instance] ring

variable {u : Theater W} (σ : Shop u)

/-- Good + coastal data for this one row. -/
structure Framed : Prop where
  tides : FieldSetup.Tides σ.market
  proper : σ.s.Proper
  window (b : σ.request.Package) (Y) :
    (σ.request.salon b Y).W =
      (u.center σ.m).showplace (stage u.g) _ (fun _ => rfl) σ.s σ.map σ.mask
  inlay : ∃ i : σ.A →+* S.E, S.Inlay u.l i σ.map
  mask : σ.mask = 1
  white {y} : y ∈ σ.market → ∃ h, MGL.toAuto h = y ∧ MGL.primePart u.p h = 1

abbrev Y : Set (Root u.g) := staticY u.g (u.center σ.m) σ.s σ.map σ.mask

abbrev salon (b : σ.request.Package) : Salon u.g := σ.request.salon b σ.Y

lemma flare (b : σ.request.Package) (Y) :
    (σ.salon b).flare = (σ.request.salon b Y).flare := by
  have e (o : Locker.Request (u.center σ.m)) (b : o.Package) :
      (o.salon b σ.Y).flare = (o.salon b Y).flare := by cases o <;> rfl
  exact e σ.request b

def Funded (r : Reservoir) (b : σ.request.Package) : Prop :=
  ∃ Y, (σ.request.salon b Y).Stock r

variable {T : Tower W.B} [T.ProductLaws] [Absorption T.K]
    {a : Dusk.Watch W T} {M : T.Lock}

section

variable {v : Audience u a M} {m : v.lineup.Seal}
  (e : Exhibit v.lineup m) (d : u.I)

/-- Extract any single row as shop. -/
abbrev ofExhibit : Shop u where
  m := m
  A := e.A
  s := e.s
  market := e.market
  map := e.map d
  mask := e.mask d
  request := e.request d

lemma framed (g : e.Good) (c : e.Coastal) : (ofExhibit e d).Framed where
  tides := g.tides
  proper := g.proper
  window := g.window d
  inlay := let ⟨i, h⟩ := c.inlay; ⟨i, h d⟩
  mask := c.mask d
  white h := let ⟨x, a, b⟩ := c.white h; ⟨x, a, b d⟩

end

variable (v : Audience u a M)

/-- Replicate this shop everywhere. -/
abbrev exhibit : Exhibit v.lineup σ.m where
  A := σ.A
  s := σ.s
  market := σ.market
  map _ := σ.map
  mask _ := σ.mask
  request _ := σ.request

lemma good (h : σ.Framed) : (σ.exhibit v).Good where
  tides := h.tides
  proper := h.proper
  window _ := h.window

lemma coastal (h : σ.Framed) : (σ.exhibit v).Coastal where
  inlay := let ⟨i, e⟩ := h.inlay; ⟨i, fun _ => e⟩
  mask _ := h.mask
  white hy := let ⟨x, e, p⟩ := h.white hy; ⟨x, e, fun _ => p⟩

variable [VelocityKit.{0}] [Serre.Available.{0}]
  {D : Daylight S} {r : Reservoir} {c : Census}
  {b : σ.request.Package}

include v in
/-- Thus one can use the static cache, compatible with joint appointments.
By `flare`, still any qualification (e.g. Festival) of this package's flare. -/
lemma stock (h : StaticReader W D r c) (g : σ.Framed) (e : σ.Funded r b) :
    (σ.salon b).Stock r :=
  let ⟨d⟩ := u.nonempty
  (h.issue _ (σ.good v g) (fun _ => b) (fun _ => e)).1 d

lemma emerald (h : StaticReader W D r c) (g : σ.Framed) (e : σ.Funded r b)
    {α : Type} (t : α → u.I) (ready : (v.lineup.reindex t).Ready) :
    ((σ.exhibit v).reindex t).Emerald D r c (fun _ => b) (fun _ => σ.Y) :=
  (h.issue _ (σ.good v g) (fun _ => b) (fun _ => e)).2 t ready

end Shop
end OAI.NumberTheory.Langlands.LatticeModifications.Civic
