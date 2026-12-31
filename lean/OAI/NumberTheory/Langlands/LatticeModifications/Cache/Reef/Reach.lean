module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Leeway
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Breakwater
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Liquid

/-!
# Spreading from high analysis at both axes

Adapted from Weave.Finish's spreads argument, using Camp
and Mirror pricing directly. Also records fatness of both planes.
Also concludes the reef argument subject to WindLaw (and other seams).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open Supply PIT Emission Cuisine Stereo DG _root_.CategoryTheory Seawall Filter Topology

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false -- interface performance

section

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

section
variable {F : Face} {π r Ω} {q : Tracer x π m} {d : Ink x π m}

private lemma width (c : Mirror F q d)
    {row v a i ℓ b f}
    (e : Earns x U m F r Ω row v a (c.tick i) ℓ b f) :
    c.radar.scan.L.price.mass ((c.radar.read i).obj ((dive x π F m).h.obj row.tgt)) =
      len (coeff x U m).C (due x U m r Ω ℓ b).tgt := by
  have g := inked_good q d
  obtain ⟨_,h⟩ := e
  obtain ⟨j,_⟩ := h _ g c.draw
  refine Eq.trans (c.radar.scan.L.price.mass_iso ((c.ken i).app row.tgt ≪≫ Row.tgtIso j)) ?_
  exact (g.mass _).trans (one_mul _)
end

variable {π h σ r rs Ω} {l : Aglet I}
    (c : Camp π h σ r rs Ω) (g : Spring π h l)
    (mileage : (h.cart σ r Ω l).Backing)

include g mileage

theorem Camp.point {w} (hot : (h.cart σ r Ω l).HotY w) :
    (((h.cart σ r Ω l).TPlane w).post (fx π h).h).Fat Ω c.mx.radar.scan pointHigh := by
  obtain ⟨b⟩ := mileage.ticket
  intro v
  exact Eventually.of_forall fun _ => c.fatX g hot (b.X (h.node v) w hot)

variable {d : Daylot Unit} {u : Seawall.Rod h d}

theorem Camp.line (bright : (h.cart σ r Ω l).Bright u) :
    (((h.cart σ r Ω l).SPlane u).post (fy π h).h).Fat Ω c.my.radar.scan
      (lineHigh d.degree) := by
  obtain ⟨b⟩ := mileage.ticket
  intro v
  exact (bright.high (h.node v)).mono fun i hot =>
    c.fatY g hot (b.Y (h.node v) (u.f.obj i) hot)

include c in
theorem Camp.spreads (bright : (h.cart σ r Ω l).Bright u) :
    Spreads h.hedgeX.grove h.posGen
      (((h.cart σ r Ω l).SPlane u).post (fy π h).h) (lineHigh d.degree) := by
  obtain ⟨b⟩ := mileage.ticket
  obtain ⟨r₀⟩ := mileage.root _ bright
  refine ⟨⟨r₀.post _⟩,?_⟩
  intro v w e bolt
  filter_upwards [bright.high (h.node v), bright.high (h.node w)] with i hv hw
  let bv := b.Y (h.node v) _ hv
  let bw := b.Y (h.node w) _ hw
  have gd : c.my.radar.scan.Good := c.my.radar.good
  let a := (h.cart σ r Ω l).hull.SAt (u.f.obj i)
  refine gd.tight (c.fatY g hv bv) (c.fatY g hw bw)
    (Row.mapHom (Nick.evalMap a (h.rawGen.map e)) (fy π h).h)
    ((r₀.post (fy π h).h).wire_iso _ bolt.1 i) ?_
  refine (c.market.highY _ g).mono fun j high => ?_
  have hj := high (c.my.tick j) (c.my.label j)
  exact (width c.my (bv.earns _ hj)).trans
    ((mileage.value e bolt hv hw hj).trans (width c.my (bw.earns _ hj)).symm)


end

theorem reefLaw [CampLaw] [WindLaw] [StationLaw] [EdenLaw]
    [Price.InitialAPI] [Lab.BookLaw] [BUP.Law] [DockLaw] [PebbleLaw] :
    ReefLaw where
  ready {_ K _ _ I S x U t m L W H Z M _ π h p s σ r rs Ω} b l ls moon rows := by
    have g : Spring π h l := ⟨moon,rows.mono fun i e => e.2.1 ▸ e.1⟩
    obtain ⟨c⟩ := CampLaw.camp b
    have funded := StationLaw.funded b.listed moon Ω
    have many : ∀ᶠ i in W.f, (carts π h σ rs Ω l i).Funded :=
      (b.rows.and g.rows).mono fun i e => StationLaw.funded e.1 e.2 Ω
    have wx := WindLaw.blows b c l g funded.toBacking (many.mono fun i e => e.toBacking)
    have cx : h.ex.Choir π p s t.fx m :=
      ⟨b.ci,b.bij,b.listed.valid.gx,b.rows.mono fun _ j => j.valid.gx⟩
    have harbor : Nonempty (Harbor (h.cart σ r Ω l) (carts π h σ rs Ω l) s) := by
      refine ⟨{
        ci := b.ci
        valid := ⟨_,b.listed.valid⟩
        woven := funded.toWoven
        safe := (many.and rows).mono fun i e =>
          ⟨e.1.toWoven,by simpa only [e.2.2.1] using e.2.2.2⟩
        fairX _ z := c.mx.fair z
        fairY _ z := c.my.fair z
        J := berth π h
        j := lands π h
        fixture := lands_fixture π h cx
        dap := slip π h
        inlet := (riverX π h c.mx).some
        boardS := ?_
        boardT := ?_
      }⟩
      · intro d ray
        obtain ⟨p,a,q,t,large,r⟩ := wx.rowS d ray
        exact ⟨p,a,q,c.my.radar.scan,t.zero,large,c.my.radar.good,
          c.line g funded.toBacking t,c.spreads g funded.toBacking t,r⟩
      · intro p hot u ok f hf
        obtain ⟨a,sub,large,r⟩ := wx.rowT p hot u ok f hf
        exact ⟨a,sub,c.mx.radar.scan,large,c.mx.radar.good,c.point g funded.toBacking hot,r⟩
    exact Harbor.ready_congr harbor.some.ready (rows.mono fun i e => by rw [e.2.1])

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
