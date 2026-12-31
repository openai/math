module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Airwaves
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Dress.Ribbon.Swatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Dress.Train
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalShoot
import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Receipt
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same

/-!
# Self illumination and the impulse response at one antenna
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Supply Rates EN _root_.Filter
open scoped Ac

variable [GenericKit.{0}] [VelocityKit.{0}] {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}

namespace Antenna

open CategoryTheory.Langlands

open _root_.Topology

variable {b : Col} {f : Face} {t : Tuner} {a : Antenna S B b f t}
  {D : Dress} {G : Show S f D}

/-- Existence of on-beat centers. We use this when the ambient face is exactly
our self-call study face, so every center string extends to a full center. -/
def Lit (a : Antenna S B b f t) : Prop :=
  ∀ᶠ i in a.s.U.f, ∃ c, a.On i c

private def Shown (a : Antenna S B b f t) (G : Show S f D) (i)
    (u : Optic (a.o.out i) S (a.s.stock D i)) :=
  ∃ c, a.On i c ∧ (G (a.s.m D i)).Shows t c u ∧ (G (a.s.m D i)).Prudent t c u

omit [VelocityKit] in
private lemma big (w : a.s.Wears D) : Tendsto (a.s.m D) a.s.U.f (comap Micro.M atTop) :=
  tendsto_comap_iff.mpr (w.valid.flight.big _ (D.keep_sub D.a_keep))

private lemma leak {p : a.s.Party a.o D} {i x d} :
    rk ((p.full i).push d (genRed d ((a.s.day a.o D).cut i x))) =
      rk (Optic.image (p.band i) d (a.s.music D i x)) *
      rk ((a.s.evening a.o D).cut i x) := by
  rw [p.cut]
  exact Camera.addOn_leak ..

private lemma shades {p : a.s.Party a.o D}
    (thin : G.Thin) (guard : a.Guards G)
    (shows : ∀ᶠ i in a.s.U.f, Shown a G i (p.band i)) :
    (a.s.lease a.o D).Shades a.s.U a.s.u p.full := by
  intro lo hl ε he
  obtain ⟨k,hk⟩ := p.he.cut_le
  have save := (big p.w).eventually
    ((Tendsto.mul_const k thin).eventually (ge_mem_nhds (by rw [zero_mul]; exact he)))
  filter_upwards [shows,guard lo hl,hk,save] with i sh lim bound small d hd x hx
  change (G (a.s.m D i)).card * super _ * k ≤ ε at small
  obtain ⟨c,hc,-,pd⟩ := sh
  have le := pd _ _ _ (lim c hc d hd x hx)
  rw [leak,p.mass]
  refine (mul_le_mul le (bound x) (rk_nonneg _) ((rk_nonneg _).trans le)).trans ?_
  rw [Stock.toll]
  have md := (a.s.evening a.o D).mass_pos i
  have dp := hl.trans_le hd
  calc
    _ = ((G (a.s.m D i)).card * super (a.s.m D i) * k) *
        ((a.s.stock D i).target * (a.s.evening a.o D).mass i) * d := by ring
    _ ≤ _ := by gcongr; exact Stock.target_le_bill _

/-- An effective sensor on the enlarged lease. -/
def Launch (a : Antenna S B b f t) (D : Dress) (η : ℝ) :=
  let j := (a.s.lease a.o D).job
  ∃ k, j.Small a.s.U a.s.u k η ∧ j.Strong a.s.U a.s.u k ∧ j.Captures a.s.U a.s.u k η

theorem Stars.launch [Serre.Available.{0}] {z η}
    (stars : Stars a a D z η)
    (call : ∀ i, RollCall (a.o.out i) a.l t z)
    (w : a.s.Wears D) (fest : a.s.Festival a.o D)
    (lit : a.Lit) : a.Launch D η := by
  obtain ⟨G,good,revenue⟩ := stars
  have ev : ∀ᶠ i in a.s.U.f, ∃ u, Shown a G i u := by
    filter_upwards [lit,(big w).eventually good.fits] with i on fits
    obtain ⟨c,hc⟩ := on
    obtain ⟨u,hu⟩ := RollCall.plays (o := a.o.out i) (by intro _ _ _ _ _; exact call i) c _ fits
    exact ⟨u,c,hc,hu⟩
  choose! k hk using fun i (h : ∃ u, Shown a G i u) => h
  obtain ⟨hc,-⟩ := fest.paid
  let p : a.s.Party a.o D := ⟨w,hc,fest.evening,Viewport.one _,fun _ => rfl,k,fest.usual⟩
  have showings : ∀ᶠ i in a.s.U.f, Shown a G i (p.band i) := ev.mono hk
  have earn := revenue p (showings.mono fun i ⟨c,h,e,_⟩ => ⟨c,h,e⟩)
  refine Lease.sensor (hc := hc) (ok := a.s.r.Allows D.hull)
    (shades good.thin good.left showings)
    a.s.pos fest.full (fun h _ _ hx => Station.Allows.mono hx h) ?_ fest.usual p.width earn
  obtain ⟨n,h⟩ := fest.tier
  exact ⟨n,h.mono fun i hi d hd x hx => ⟨hi d hd x hx,hx.2⟩⟩

open Terrain FieldSetup.Scope.Quake

variable (a)

omit [VelocityKit] in
lemma selfLit (full : f = a.s.f) : a.Lit := by
  obtain ⟨_,_,near⟩ := a.s.light.near
  refine near.mono ?_
  rintro i ⟨z,hz,-⟩
  let k : f.slots := ⟨_,a.has⟩
  have single (h : f.slots) : k = h := by
    have e : f.slots = {a.s.j} := (congrArg Face.slots full).trans a.s.slots
    exact Subtype.ext (Finset.mem_singleton.mp (e ▸ h.property)).symm
  have comp : (a.s.q i).Complete := ordinary_complete a.s.ordinary
  obtain ⟨x,hx⟩ := (comp false).2 ⟨z,a.s.blot.addr (a.drift i)⟩
  let c : a.Center i := fun h => by rw [← single h]; exact x
  have hc : c k = x := rfl
  refine ⟨c,?_⟩
  change a.s.blotter.AtBeat _ _ (c k)
  rw [hc]
  exact ⟨(show a.s.blotter.center i = some z from hz).trans
    (congrArg some (congrArg FieldSetup.Scope.Quake.Site.string hx).symm),
    congrArg FieldSetup.Scope.Quake.Site.label hx⟩

variable [Serre.Available.{0}]
  {good : ∀ {I} (o : Beacon B I), S.Scope o.p → Prop}
  {z : ℝ}

theorem impulse
    (waves : Airwaves good) (g : good a.o a.l)
    (call : ∀ i, RollCall (a.o.out i) a.l t z)
    (full : f = a.s.f)
    (e : ∀ᶠ W : ℚ in atTop, ∀ D : Dress, D.W = W → a.s.Wears D → a.s.Festival a.o D)
    {A : Badges} {b₀ : Badge}
    (sub : A.face ⊆ f) (M : Jet.Mint a.s.x)
    (jet : Jet a.s.U a.s.x a.s.k b₀ A)
    {η : ℝ} (pos : 0 < η) :
    ∃ D : Dress, D.Ribbon a.s.U a.s.x a.s.k A ∧ a.s.Wears D ∧
      a.s.Festival a.o D ∧ a.Launch D η := by
  have v := waves.traffic (a := a) (a' := a) g g ⟨rfl,rfl,rfl,rfl⟩ z η pos
  obtain ⟨_,⟨n,hn,v⟩,e,d⟩ := (v.and_eventually (e.and (jet.ready M sub))).exists
  obtain ⟨D,r,face,rfl,width,count⟩ := d n hn
  have w : a.s.Wears D := r.wears jet (face.trans full)
  have fest := e D width w
  exact ⟨_,r,w,fest,(v D width count w w).launch call w fest (a.selfLit full)⟩

end Antenna

end OAI.NumberTheory.Langlands.LatticeModifications.Point
