module
public import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Bend
public import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Flux.Surge

/-!
# Completing the circuit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Storm
open ArithmeticIntersections Arith LatticeModifications Supply Emission ArithmeticShtukas Gig Choreo Cuisine Tide Stereo Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {D : Daylight S} {a : S.QuakeShape}

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {c : Counter W}

variable {X : WireSys W.bg.N}
  {r s : Rider c a} {t : r.Place} {u : s.Place}

def Channel (D : Daylight S) (b : Bend r X) (b' : Bend s X) : Prop :=
  ∀ {I : Type} {U : UFrame I} {E : U.Epoch}
    (K : Career W.shop U (fun _ => c.seat.sys)) (wide),
    K.Runs → K.f ⊆ c.face →
    b.Paid D K E wide → b'.Paid D K E wide →
    K.ReadsTatted (r.meet b.copy U) wide ∧
    K.ReadsTatted (s.meet b'.copy U) wide ∧
    K.Coupled (r.meet b.copy U) (s.meet b'.copy U) wide

theorem complete (pr : Prism W.shop) (g : Delight W D)
    (hr : r.Scene t D) (hs : s.Scene u D)
    {b : Bend r X} {b' : Bend s X} (br : b.Open t) (bs : b'.Open u)
    (h : Channel D b b') : Bolt r t s u := by
  refine Flux.surge ?_ g hr hs
  constructor
  intro I U ci d m k
  have k' := s.change_rank u k
  obtain ⟨l,r,m⟩ := h (c.series d m) _ (scene_runs g hr k) hr.sky.sub
    (br.paid g hr k) (bs.paid g hs k')
  have e := br.echo pr g hr k
  have f := bs.echo pr g hs k'
  exact ⟨echo_tat e rfl rfl l,echo_tat f rfl rfl r,echo_coupled e f m⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Storm
