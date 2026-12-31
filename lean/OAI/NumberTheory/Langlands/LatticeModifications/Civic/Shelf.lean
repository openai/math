module

public import OAI.NumberTheory.Langlands.LatticeModifications.Civic.Shop
public import OAI.NumberTheory.Langlands.LatticeModifications.Civic.Lacuna
public import OAI.NumberTheory.Langlands.LatticeModifications.Buyer

/-!
# Silver for deployment

W commissioning on a sector:
joint silverware for any nonempty finite roster, via a single framed shop and
a single static salon. Thus roster-wide aggregate W reference on the
eligible assays, as well as availability of clearance and transfer
of stamps to a suitable extension of any user level.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Civic
open ArithmeticIntersections Arith FundamentalCurve Supply Solo Billet Twilight Clearance Slam Couture
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

open Inspector Moray Filigree Wall Perigone

variable {u : Theater W}

namespace Poster

variable (x : Poster u) (b : Bool)

abbrev θ := x.event.play x.drop
abbrev t := x.slate.t u.g
abbrev K := x.slate.zone
abbrev till := (x.θ.site x.t).side b
abbrev tillNo := if b then x.θ.pair.y else x.θ.pair.x

abbrev pulse (Q : Pantry u.g) (v : S.FanMap) : Pulse u :=
  ⟨Q, x.t, x.K, x.till b, x.tillNo b, v⟩

lemma till_slot {x : Poster u} {D} (hx : x.Valid D) (b : Bool) :
    x.till b ⊆ x.face ∧ Cove u.g x.K x.t (x.till b) (x.tillNo b) := by
  cases b
  · exact ⟨Finset.subset_union_left.trans hx.covers,
      (hx.safe.slate.cove hx.safe.cusp 0).mono x.drop.subG ⟨_, x.drop.pinG⟩⟩
  · exact ⟨Finset.subset_union_right.trans hx.covers,
      (hx.safe.slate.cove hx.safe.cusp 1).mono x.drop.subF ⟨_, x.drop.pinF⟩⟩

end Poster

variable {T : Tower W.B} [T.ProductLaws] [Absorption T.K]
  {a : Dusk.Watch W T} {R M : T.Lock}
  [VelocityKit.{0}] [Serre.Available.{0}]

/-- W credentials on this sector at this level, before any choice of
voice or aperture. Use in particular for R the Gal level. -/
structure Shelf (x : Poster u) (D : Daylight S) (r : Reservoir) (c : Census)
    (g : Audience u a R) (σ : Shop u) (k : σ.request.Package)
    (v : S.FanMap) : Prop where
  frond (d : u.I) : Frond D r c (u.donor d).out u.l
  stock : (σ.salon k).Stock r
  valid : x.Valid D
  consign : ∃ (N : Type) (A : Coffer u.g N),
    (σ.exhibit g).Typed v (fun _ => A) ∧
    ∀ {α : Type} [Finite α] [Nonempty α] (rte : α → u.I),
      ∃ s : Silverware g.seat N, ∀ i {f j}, f ⊆ x.face →
        Cove u.g x.K x.t f j → ∀ z : Voice x g,
          (z.q (rte i)).p.Polish D r c (σ.salon k).pantry x.K f j v A s

namespace Shelf
variable {x : Poster u} {D : Daylight S} {r : Reservoir} {c : Census}
    {g : Audience u a R} {σ : Shop u} {k : σ.request.Package} {v : S.FanMap}
    (h : Shelf x D r c g σ k v)

include h

lemma shipment :
    ∃ (N : Type) (A : Coffer u.g N),
    (σ.exhibit g).Typed v (fun _ => A) ∧
    ∀ {α : Type} [Finite α] [Nonempty α] (rte : α → u.I),
      ∃ s : Silverware g.seat N, ∀ i b (z : Voice x g),
        (z.q (rte i)).p.Silver D r c (σ.salon k).pantry x.K (x.till b) (x.tillNo b) v A s := by
  obtain ⟨N, A, ty, ship⟩ := h.consign
  refine ⟨N, A, ty, ?_⟩
  intro α _ _ rte
  obtain ⟨s, a⟩ := ship rte
  refine ⟨s, fun i b z => ?_⟩
  obtain ⟨sub, cove⟩ := Poster.till_slot h.valid b
  exact (a i sub cove z).silver

lemma silver (d : u.I) (b : Bool) (z : Voice x g) :
    ∃ (N : Type) (A : Coffer u.g N) (s : Silverware g.seat N),
      (z.q d).p.Silver D r c (σ.salon k).pantry x.K (x.till b) (x.tillNo b) v A s := by
  obtain ⟨_, _, _, a⟩ := h.shipment
  obtain ⟨_, p⟩ := a (fun _ : Unit => d)
  exact ⟨_, _, _, p () b z⟩

theorem lacuna (b : Bool) : Lacuna (x.pulse b (σ.salon k).pantry v) D r c g where
  frond := h.frond
  tie d d' :=
    let ⟨_, _, _, a⟩ := h.shipment
    let ⟨s, p⟩ := a (fun i : Bool => if i then d' else d)
    ⟨s.opal, (p false b (g.user x d)).punch, (p true b (g.user x d)).punch⟩

theorem clears (d : u.I) (b : Bool) (z : Voice x g) :
    (z.q d).p.Clears D r (σ.salon k).pantry x.K (x.till b) (x.tillNo b) v :=
  (h.lacuna b).issue d

/-- From the credentials at R we get the pledge for the user,
without needing clearance at user level.
Use R open (in particular take the Gal audience here).
-/
theorem pledge (hr : IsOpen (R.H : Set T.K))
    {user : Audience u a M} (z : Voice x user) (d : u.I) (b : Bool) :
    (z.q d).p.Pledged D (σ.salon k).pantry x.K (x.till b) (x.tillNo b) v :=
  let ⟨_, _, _, s⟩ := h.silver d b (g.user x d)
  Moray.Pantry.Gum.pledged s.gum (galaxy M R hr)
    ((a.sheet (u.entry T d).donor).still.comp (joint M R).unarySub.incl)
    rfl (peek M R) rfl

end Shelf
end OAI.NumberTheory.Langlands.LatticeModifications.Civic
