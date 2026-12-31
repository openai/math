module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Chalet.Logfire
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Cloche
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Brooch
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Undersigned
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Spread.Brazier
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Spread.Lightshow

/-! Service range. Hot under explicit static and infrastructure hypotheses. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open _root_.Filter _root_.Topology Wall Supply MGL
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    [GenericKit.{0}] [VelocityKit.{0}]
    {B : Backdrop} {hub : Supply.Col} {f : Face} {tune : Tuner}
    {a a' : Antenna S B hub f tune}
    {t : Deck a.s} {R : Record t}
variable [HaveLocale] [Serre.Available.{0}]

theorem range
    (record : R.Ready)
    (sig : ∀ r : Treaty R, r.Good → r.Undersigned)
    (pos : 0 < S.clock.totalDim)
    (roof : S.RoofLaws)
    (law : ∀ᶠ x in atTop, Rollcall a x)
    (sound : a.SoundWaves)
    (cover : a.TorchMasks a') :
    a.chalet.Warm a' := by
  obtain ⟨r,g,cove,apart⟩ := Treaty.issue record pos a.chalet.cove
  refine ⟨_,_,_,r.pantry,shore_dim _,g.pantry,r.race,⟨apart,cove⟩,r.γ,g.γ,?_⟩
  intro b clean γ _ _ _ T tight _ _ cmp _ _ z
  obtain ⟨β,p,issued⟩ := Spread.issue roof g clean tight γ cmp
  refine ⟨β,p,?_⟩
  filter_upwards [issued,law,cover,eventually_ge_atTop z]
    with x get hot mask high _ tray neat D together
  obtain ⟨_,spacing⟩ := neat.spaced
  obtain ⟨q,v,rfl,bq,rfl,rfl⟩ := get tray spacing.mem neat.roof
  rw [← bq] at together ⊢
  obtain ⟨N,l,r',light⟩ := mask together.lead together.partner
  obtain ⟨G,h⟩ := v.lamp together.lead together.width N
  refine ⟨_,v.close,_,g.pools neat.loss,G,h.good together.partner l r' high,?_⟩
  intro P watch
  exact Spread.heat v sound P (sig r g) together.toSizes (h.awake v hot light P watch)

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
