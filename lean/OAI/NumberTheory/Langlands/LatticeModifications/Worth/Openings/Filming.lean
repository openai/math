module

public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Opening
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Tubular
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Vital
import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Secant
import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Tip.RadialTube

/-!
# The standalone camera

From fleet vitality, constant-fare shelf, tube law, and opening
stock.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter Wall Campaign ClockData.PeakWidth _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {K : LabelKit} {R : RateAtlas K}

def Openings [Roofs] (l : S.Scope p) : Prop :=
  ∀ {s : Spire l}, s.q.InSeason → s.Sane → s.Rational → ∀ {d : PeakRent s},
    d.Valid → ∀ (Ω : Mask S), 0 < (Offset.Haar S.n F S.b).real Ω →
    ∃ (hΩ : Set.Nonempty (Ω : Set (Offset S.n F))) (a : Airspace s),
      a.Valid ∧ ∀ z, d.Wide z → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∃ P : Dome (l.imprint hΩ) a.fan,
          a.Stocked P n Ω z 0 ((Offset.Haar S.n F S.b).real Ω * (raw s.w z + ε))

variable [GenericKit.{0}] [Serre.Available.{0}] [Roofs]
  [SteadyRoofs] [BrowseRoofs] [RadialRoofs] [HaveLandings] [HaveLayout]

theorem Openings.camera {l : S.Scope p} {H : Fleet R p} (supply : Openings l)
    (vit : H.Vital.{0} l) (tube : H.Tubular l)
    (shelf : H.ShelfLaw l (·.InSeason)) :
    Camera H l where
  reel r T v one A val hv ok _ _ _ _ _ _ :=
    let h := shelf r T.D T.has val ok (r.live_top _ _) one hv
    Capsule.hasReel h.rich h.isOpen
  bound := by
    intro I U _ y r T v one A val hv ok s sane stay slots _ rat d rent z wide totalEq t pos Ω mass
    have h := shelf r T.D T.has val ok (r.live_top _ _) one hv
    have hx : s.x ∈ A.slots := slots.symm ▸ s.x_mem
    have shape : y s.x = s.q.shape := congrArg FieldSetup.Scope.Quake.shape stay.x
    obtain ⟨hΩ,a,ha,stock⟩ := supply (stay.x ▸ ok _ hx) sane rat rent Ω mass
    obtain ⟨L,l⟩ := activeLayout val
    have lim : Tendsto v.width U.f (𝓝 1) :=
      tendsto_const_nhds.congr (fun i => (one i).symm)
    have o : a.Office r A v ((T.cap r A).dialTone hv v) L :=
      ⟨⟨ha,stay,slots⟩,rfl,(vit r T.D T.has v ⊤ val hv).1 lim,l,h.rich⟩
    have native : S.clock.Native p ((y s.x).order false) s.w := shape.symm ▸ sane.native
    have bend := tube r T val ⟨1,one_pos, .of_forall fun i => (one i).ge⟩ ⟨s.x,hx⟩
      ((val.legal _ hx).neutral false) (shape.symm ▸ sane.ordinary) native hv
    refine secant (t := t) (hΩ := hΩ) o.axis val.v one h.rich
      (mul_pos (r.s0.sigma_pos _) mass).le wide ?_ ?_
    · intro _ lt _ cover
      apply (Capsule.hasReel h.rich h.isOpen).forms.le
      exact bend.focus sane.diff native pos lt cover
    · intro y hy tot ε pe
      filter_upwards [stock y hy ε pe] with n h
      obtain ⟨P,u⟩ := h
      exact ⟨P,u.bright,by rw [mul_assoc]; exact u.tail o (tot.trans totalEq) (fun _ hi => hi)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Worth
